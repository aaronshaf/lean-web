import Codecs.Av1.Check

/-!
# Tiles at a large scale

The second way to decode of AV1 (§7.3): some tiles of a number of frames, by a list that says which, each made from a frame that whoever asks for it gives. They come out as one picture, one tile
beside the other.
-/

namespace Codecs.Av1

open Notation

/-- What the tiles of a list are decoded with (§7.3.1). -/
structure TileList where
  /-- A sequence header and a frame header, as OBUs with their sizes. -/
  headers : ByteArray
  /-- The frames that tiles are made from, 128 at most. Each has the size of the frame that the header says. -/
  anchors : Array Frame
  /-- The list, an OBU with its size. -/
  list : ByteArray
deriving Inhabited

/-- The planes of a frame as the program has them: rows of samples. -/
def planesOf (f : Frame) : Arr :=
  .arrays 0 (f.planes.map fun p => .arrays 0 (Array.ofFn (n := p.height) fun y => .numbers 0 (Array.ofFn (n := p.width) fun x => ((p.sample x y).toNat : Int)) nothing) .empty) .empty

/-- A tile that is decoded, `w` by `h` luma samples from `left` and `top` on in the frame that the program works on: its samples of one plane go into the picture (§7.3.1, §7.3.2). -/
def putTile (frame picture : Arr) (left top toLeft toTop w h : Nat) : Arr :=
  h.fold (init := picture) fun y _ all =>
    let row := frame.array (top + y : Nat)
    all.change (toTop + y : Nat) fun own => w.fold (init := own) fun x _ own => own.putNumber (toLeft + x : Nat) (row.number (left + x : Nat))

/-- Decode the tiles of a list into one picture. The text says nothing of the samples that no tile covers: they are 0. A stream that does not keep to what §7.3.1 asks is refused by the
place of what does not hold. -/
def decodeTiles (t : TileList) : Decoded (Option Frame) Error := match checkedLinked with
  | .error why => { output := none, used := 0, ended := .unsupported why }
  | .ok l =>
    let set (x : String) (n : Int) (s : Notation.State) := (l.set x n s).getD s
    let run (f : String) (all : List Int) (s : Notation.State) := if s.signal = .on then l.call f all s else s
    let number (x : String) (s : Notation.State) : Nat := ((l.number x s).getD 0).toNat
    let at_ (x : String) (i : Nat) (s : Notation.State) : Nat := ((l.array x s).number i).toNat
    -- The headers: OBUs one after the other.
    -- No temporal unit begins with them, so no delimiter says that no frame header is there yet.
    let s := (List.range t.headers.size).foldl (init := set "SeenFrameHeader" 0 (set "Is_Large_Scale" 1 { l.start with input := t.headers })) fun s _ =>
      if s.position / 8 ≥ s.input.size then s else
        let s := run "open_bitstream_unit" [(s.input.size - s.position / 8 : Nat)] s
        if number "obu_type" s = 1 then run "expect_anchor_frames" [] s else s
    -- The list: its header and its size, and then what it says of all its tiles.
    let s := run "obu_header" [] { s with input := t.list, position := 0 }
    let s := run "leb128" [] s
    let entries := s.position
    let s := run "tile_list_obu" [] s
    let sizes := if s.signal != .on then none else
      let first := entries + 32
      -- Each entry has five bytes before its data: the frame, the place of the tile, and the size.
      let byte (n : Nat) : Nat := if h : n < t.list.size then t.list[n].toNat else 0
      let step (all : List (Nat × Nat × Nat × Nat × Nat) × Nat) (_ : Nat) :=
        let (all, n) := all
        let size := byte (n + 3) * 256 + byte (n + 4) + 1
        ((byte n, byte (n + 1), byte (n + 2), n + 5, size) :: all, n + 5 + size)
      some ((List.range (number "tile_count_minus_1" s + 1)).foldl step ([], first / 8)).1.reverse
    match sizes with
    | none => { output := none, used := 0, ended := ending s }
    | some all =>
      let (subX, subY) := (number "subsampling_x" s, number "subsampling_y" s)
      let (width, height) := (at_ "MiColStarts" 1 s * 4, at_ "MiRowStarts" 1 s * 4)
      let across := number "output_frame_width_in_tiles_minus_1" s + 1
      let (outWidth, outHeight) := (across * width, (number "output_frame_height_in_tiles_minus_1" s + 1) * height)
      let empty (w h : Nat) : Arr := .arrays 0 (Array.replicate h (.numbers 0 (Array.replicate w 0) nothing)) .empty
      let start := [empty outWidth outHeight, empty (outWidth >>> subX) (outHeight >>> subY), empty (outWidth >>> subX) (outHeight >>> subY)]
      let last := at_ "ref_frame_idx" 0 s
      let (s, planes) := all.zipIdx.foldl (init := (s, start)) fun (s, planes) ((anchor, row, column, data, size), tile) =>
        match t.anchors[anchor]? with
        | none => (if s.signal = .on then s.stop (.unsupported "a frame that a tile is made from, which was not given") else s, planes)
        | some own =>
          let s := setArray l "FrameStore" last (planesOf own) s
          let s := run "use_anchor_frame" [] s
          let s := set "anchor_tile_row" row (set "anchor_tile_col" column (set "tile_data_size_minus_1" (size - 1 : Nat) s))
          let s := run "decode_camera_tile" [] { s with position := 8 * data }
          if s.signal != .on then (s, planes) else
            let frame := l.array "CurrFrame" s
            let (left, top) := (at_ "MiColStarts" column s * 4, at_ "MiRowStarts" row s * 4)
            let (toLeft, toTop) := (width * (tile % across), height * (tile / across))
            (s, planes.zipIdx.map fun (picture, i) =>
              let (x, y) := if i = 0 then (0, 0) else (subX, subY)
              putTile (frame.array i) picture (left >>> x) (top >>> y) (toLeft >>> x) (toTop >>> y) (width >>> x) (height >>> y))
      let own : Option Frame := if s.signal != .on then none else do
        let planes ← planes.zipIdx.mapM fun (rows, i) => if i = 0 then Plane.ofRows rows outWidth outHeight else Plane.ofRows rows (outWidth >>> subX) (outHeight >>> subY)
        return {
          bitDepth := number "BitDepth" s, subX, subY, planes := planes.toArray
          signals := signals (number "color_primaries" s) (number "transfer_characteristics" s) (number "matrix_coefficients" s) (number "color_range" s)
            ((l.number "chroma_sample_position" s).getD nothing) }
      { output := own, used := if own.isSome then t.list.size else 0, ended := ending s }
where
  ending (s : Notation.State) : End Error := if s.signal = .on then .done else match s.why with
    | .none => .done
    | .input => .needsInput
    | .nothing f _ => .error (.undefined f)
    | .refused f _ => .error (.refused f)
    | .limit name => .limit name
    | .unsupported what => .unsupported what
  /-- An array of a shared variable at one place. -/
  setArray (l : Linked) (x : String) (i : Nat) (own : Arr) (s : Notation.State) : Notation.State := match l.names.slots[x]? with
    | some (.sharedArray x _) => { s with sharedArrays := s.sharedArrays.modify x (·.change i fun _ => own) }
    | _ => s

end Codecs.Av1
