import Pdf.Gen.Syntax
import Pdf.Gen.Graphics
import Pdf.Gen.Text
import Pdf.Gen.Rendering
import Pdf.Gen.Transparency
import Pdf.Gen.Interactive
import Pdf.Gen.Multimedia
import Pdf.Gen.Interchange
import Pdf.Gen.Linearized

namespace Pdf.Gen

/-- Every table of entries. -/
def tables : List Table := [Stream, FlateLzwParameters, FaxParameters, Jbig2Parameters, DctParameters, CryptParameters, Trailer,
  ObjectStream, CrossReferenceStream, HybridTrailer, Encryption, StandardEncryption, PublicKeyEncryption, CryptFilter, PublicKeyCryptFilter,
  EncryptedPayload, Catalog, PageTreeNode, Page, NameDictionary, Resources, NameTreeNode, NumberTreeNode, Function, SampledFunction,
  ExponentialFunction, StitchingFunction, FileSpecification, EmbeddedFile, EmbeddedFileParameters, CollectionItem, CollectionSubitem,
  Extensions, DeveloperExtensions, GraphicsState, CalGray, CalRgb, Lab, IccProfile, DeviceNAttributes, DeviceNProcess, DeviceNMixingHints,
  TilingPattern, ShadingPattern, Shading, FunctionShading, AxialShading, RadialShading, FreeFormShading, LatticeFormShading,
  PatchMeshShading, Image, AlternateImage, FormXObject, GroupAttributes, FormReference, OptionalContentGroup, OptionalContentMembership,
  OptionalContentProperties, OptionalContentConfiguration, OptionalContentUsage, UsageApplication, Type1Font, Type3Font, Encoding,
  CidSystemInfo, CidFont, CMapStream, Type0Font, FontDescriptor, CidFontDescriptor, FontFile, ToUnicodeCMap, Type1Halftone, Type6Halftone,
  Type10Halftone, Type16Halftone, Type5Halftone, SoftMask, SoftMaskImage, TransparencyGroup, ViewerPreferences, Outline, OutlineItem,
  Collection, CollectionSchema, CollectionField, CollectionSort, CollectionColors, CollectionSplit, Folder, Navigator, PageLabel, Thread,
  Bead, Transition, NavigationNode, Annotation, BorderStyle, BorderEffect, Appearance, MarkupAnnotation, ExternalDataAnnotation,
  TextAnnotation, LinkAnnotation, FreeTextAnnotation, LineAnnotation, SquareCircleAnnotation, PolygonPolylineAnnotation,
  TextMarkupAnnotation, CaretAnnotation, StampAnnotation, InkAnnotation, PopupAnnotation, FileAttachmentAnnotation, SoundAnnotation,
  MovieAnnotation, ScreenAnnotation, WidgetAnnotation, AppearanceCharacteristics, WatermarkAnnotation, FixedPrint, RedactionAnnotation,
  Action, AnnotationActions, PageActions, FieldActions, DocumentActions, GoToAction, RemoteGoToAction, EmbeddedGoToAction, Target,
  GoToDpAction, LaunchAction, WindowsLaunchParameters, ThreadAction, UriAction, Uri, SoundAction, MovieAction, HideAction, NamedAction,
  SetOcgStateAction, RenditionAction, TransitionAction, GoTo3DViewAction, EcmaScriptAction, RichMediaExecuteAction, RichMediaCommand,
  InteractiveForm, Field, VariableTextField, CheckBoxRadioButtonField, TextField, ChoiceField, SignatureField, SignatureFieldLock,
  SignatureSeedValue, CertificateSeedValue, SubmitFormAction, ResetFormAction, ImportDataAction, FdfTrailer, FdfCatalog, Fdf,
  EncryptedFdfFile, FdfEcmaScript, FdfField, IconFit, FdfPage, FdfTemplate, FdfNamedPageReference, FdfAnnotation, Signature,
  SignatureReference, DocMdpParameters, UsageRightsParameters, FieldMdpParameters, DocumentSecurityStore, ValidationInformation,
  Permissions, LegalAttestation, Viewport, Measure, RectilinearMeasure, NumberFormat, GeospatialMeasure, GeographicCoordinates,
  ProjectedCoordinates, PointData, Requirement, SpecificRequirement, RequirementHandler, Rendition, RenditionMhBe, MediaCriteria,
  MinimumBitDepth, MinimumScreenSize, MediaRendition, SelectorRendition, MediaClip, MediaClipData, MediaPermissions, MediaClipDataMhBe,
  MediaClipSection, MediaClipSectionMhBe, MediaPlayParameters, MediaPlayParametersMhBe, MediaDuration, MediaScreenParameters,
  MediaScreenParametersMhBe, FloatingWindowParameters, MediaOffset, MediaOffsetTime, MediaOffsetFrame, MediaOffsetMarker, Timespan,
  MediaPlayers, MediaPlayerInfo, SoftwareIdentifier, Sound, Movie, MovieActivation, Slideshow, Annotation3D, Activation3D, Stream3D,
  AnimationStyle3D, Reference3D, View3D, Projection3D, Background3D, RenderMode3D, LightingScheme3D, CrossSection3D, Node3D, ExternalData3D,
  Units3D, Measurement3D, LinearMeasurement3D, PerpendicularMeasurement3D, AngularMeasurement3D, RadialMeasurement3D, CommentNote3D,
  ProjectionExternalData, RichMediaAnnotation, RichMediaSettings, RichMediaActivation, RichMediaDeactivation, RichMediaAnimation,
  RichMediaPresentation, RichMediaWindow, RichMediaPosition, RichMediaContent, RichMediaConfiguration, RichMediaInstance, RichMediaView,
  ViewParameters, MetadataStream, ComponentWithMetadata, DocumentInformation, PagePiece, PagePieceData, MarkInformation, StructureTreeRoot,
  StructureElement, Namespace, MarkedContentReference, ObjectReference, StructureAccess, AttributeObject, UserProperties, UserProperty,
  ArtifactProperties, LayoutAttributes, BlockLayoutAttributes, InlineLayoutAttributes, ColumnAttributes, ListAttributes,
  PrintFieldAttributes, TableAttributes, ArtifactAttributes, WebCapture, ContentSet, PageSet, ImageSet, SourceInformation, UrlAlias,
  WebCaptureCommand, WebCaptureSettings, BoxColorInformation, BoxStyle, PrinterMarkAnnotation, PrinterMarkForm, Separation, OutputIntent,
  DestOutputProfileReference, TrapNetworkAnnotation, TrapNetworkAppearance, OpiVersion, Opi13, Opi20, DocumentPartRoot, DocumentPart,
  AssociatedFiles, Linearization]

end Pdf.Gen
