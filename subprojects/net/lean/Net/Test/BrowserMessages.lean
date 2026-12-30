/-!
# What three browsers send for WebRTC, and first of all over TCP

Two `RTCPeerConnection`s in one page, with a small program between them that keeps what goes by, on Dec 30 2026. They had no
network but one of their own with the address 192.0.2.1, which is for examples (RFC 5737), and each browser had made its keys
and certificates for this page.

- `client13` and `server13` are the records of DTLS that are not encrypted when the two sides speak with each other, which is
  DTLS 1.3 in all three.
- For `client12` and `server12` a program with OpenSSL 3.5.9 that only speaks DTLS 1.2 stood between them, so that each side
  spoke with OpenSSL.
- `offer` and `answer` are their descriptions of the session, line by line, and `candidates` their addresses.
- `tls` is the record with the ClientHello that a page over `https:` begins with. WebKit takes its TLS from the system that it
  runs on, so there is none of it here.
-/

namespace Net.Test.Browsers

/-- What one browser sent: records in hexadecimal digits, and lines. -/
structure Browser where
  name : String
  client12 : List String
  server12 : List String
  client13 : List String
  server13 : List String
  offer : List String
  answer : List String
  candidates : List String
  tls : Option String := none

def chromium : Browser where
  name := "Chromium 159.0.8154.112"
  client12 := ["
    16feff00 00000000 00000004 a3010005 85000000 00000004 97fefd3d 6e679eb6 a03447e8 b35c1c5e 219e05fc 502866fe b9f5157c
    d233afdf c862d300 00001c13 01130213 03c02bc0 2fcca9cc a8c009c0 13c00ac0 14009c00 2f003501 00053f00 0a000a00 0811ec00
    1d001700 18000e00 09000600 01000800 07000033 04ea04e8 11ec04c0 e249c125 5951719a 67377b56 62c52c45 5280f2b3 c72c222f
    1cf0b367 473df4fa 6ba19522 9011952a 38a49fc5 02d9d987 5e5a0e53 e92e2426 c0af5883 f5468440 4a2a3093 0fd32793 df5139df
    d5170f10 3c4c38bc 8de092a1 c3c33012 897ef035 bd525eb2 4b8a9467 8b799116 b6aa92d0 2c1fbf23 4c07bc09 564cba44 252d5dd5
    c3f1b9ac c38c57ca 0963cf69 c060ba44 b5e79ffc 8989b019 3120e0bc 79a3b5f1 9179eaa8 b364694b e4336478 1131d502 145e9a77
    e3d77e9c 9b3f5754 9a769074 9d63565c 05901c76 35c90925 60510391 f37bc126 c5f27ab0 a90c48fe 50055644 14637ac6 c0684cae
    bc25b439 701191bc 92509730 094fa612 cfd37114 2d3480e3 e98e3fe1 5afff999 8b0b4087 d86f6fa6 82934aad 0202cd22 82c7f926
    7252855b 5d3c1266 e9a64d7c 2f06878c 65fa585e 227c2870 19212614 58452214 a62e1336 597354c0 ec821053 695d1aa6 55bbf8ad
    e3100f7a b03a50b1 969de61a 5deb91e5 37bb63e3 c65505ab 70845ce6 564cd1a4 7c2e4866 62182c3e 56b61427 2cfcf63a 006d6786
    8289ded3 34f1a2c8 e2543712 583675ca 63ff6946 3be92374 75943894 ae1920a6 36547ac4 85755714 0f84abcc db9c68c7 4237a778
    b1b27b92 75208942 e652347b b95123b4 6a364292 51cf7252 c4f58c1a 9f7782c1 db1dd26a b5e410cf d5d0a51d ca9dcef5 04d25108
    cfbcc6fa 1c8ff28c 2b7f078b a09865ab 5412bd76 4d216530 d16015b3 dc738070 8127676a d4bc92ed 808bb8e0 a6ace812 6f4595d2
    709c2e99 cbe5d034 ca130135 c222dbb8 031cb15c 66847aaf 958f2722 a22376b3 c7763489 79c1eda1 60a2078e 3e310039 cca69859
    4dbdf3c0 985440b5 9444179c 9f452252 fc1b9f16 2c5f597b 8d5cd6ae 951c9698 057e459b 5a750a96 3532ca3c c79116c2 2c832a03
    0a60b0c8 23441ed4 74c88630 51823242 043428a0 62ec2286 47b0a663 a5cb63e2 012ed71b 810b16e7 535543e4 0ec2d8c5 7d479a6f
    427e4603 5d25172b 6ca94c30 186fb2a5 1762cb4d 6592610a 87005744 70599210 a1618797 1132f718 2e2f1742 5637c348 403a54f3
    7086eb4c e2151612 e23ccb31 5856757f aad4951a 797f8845 7039062c 559491e0 58a706c1 be3150be 6ab3bb44 eab521d9 4a1168ce
    6d9897ac e59c1a8c 5d42482c 36180630 a71558e5 2410417c 7f2c533f a51ac055 bc7a8c86 bb3529e2 c3c65bc0 4b8b573e e64c5563
    91375bf5 af2fe072 252ac9b8 0a92d8fc 7550c508 76307e71 cbab4ba4 bf38a6bf b9991d09 b50c0992 075f2317 2e62c44a 89c39713
    9a9b497f 96e9a6e4 d178349a 1fa53303 98445322 29553f90 4fe512a5 45b848fb 28599f72 6982ac4f 124975fc c760e2c4 38b5202e
    784655a0 e253baca 51356728 dd642ef7 8765a3bc 936d6b4a 15c90de7 080b4291 7213f149 74c42e61 3c45cd8c baad8b42 43fc2c2c
    0664c6f4 0190cb56 a2f33ac4 db59dfca 43d7dcbe 42e96174 6c9cda83 b83c030d b0504d35 0380b153 c23a429e 2661c4dd e0a93f40
    4212f230", "
    16feff00 00000000 00000100 fa010005 85000000 04970000 ee07b99a d2f202e2 8738ffc5 a583eb37 7403971e 096ba720 99045b50
    73899890 3c8ef0db 1594c661 60a0640a 90b695e7 4f175867 8202c846 92644a03 4a96b624 1983a4ca e28ce653 1ac19417 ada5b3e3
    8a09a896 ca1fbc6e 4d93baad 5768f8c8 569adc73 b9d2484e f5d6f20a 46791486 714ef44f 5343372b ad95f02c 5285fafc 59118532
    41150647 ea932cd4 8ea767cb 6d2e7ca5 10001d00 20604133 3ed99f6a 9ead08e8 3d9bb0bc 34890891 8e714ff9 708f2f5f 21388295
    15002d00 02010100 2b000504 fefcfefd 000d0014 00120403 08040401 05030805 05010806 06010201 00170000 000b0002 0100ff01
    000100", "
    16fefd00 00000000 00000201 2b0b0001 1f000100 00000001 1f00011c 00011930 82011530 81bda003 02010202 0900bb9d bc302fe7
    00e0300a 06082a86 48ce3d04 03023011 310f300d 06035504 030c0657 65625254 43301e17 0d323631 32323930 35303032 305a170d
    32373031 32393035 30303230 5a301131 0f300d06 03550403 0c065765 62525443 30593013 06072a86 48ce3d02 0106082a 8648ce3d
    03010703 42000483 d402ae0c 28dc1096 ca4863d9 6517b7cd fb7937d0 2c1b09fe 8f2c8d6c bad16268 0fb93ea0 2df6a01c 5bbbe85b
    b5793a55 dddbf7b3 681186de 75f16766 bc266d30 0a06082a 8648ce3d 04030203 47003044 022053d2 96ee9d3c 8ca65c4e 96f7ee82
    914b3c09 e53ef8bd 182761eb 1baf97ef 99c10220 357e4dc2 94a5ba04 e82a83cd 46c62d56 73a66753 aebb1356 b75379fb 319fb903", "
    16fefd00 00000000 00000300 2d100000 21000200 00000000 2120d0e5 84bd1635 c543a447 0c4ec3d9 c31270a1 e9550623 b2b156df
    2c5de86c 121d", "
    16fefd00 00000000 00000400 570f0000 4b000300 00000000 4b040300 47304502 203093bd c3ed01d9 dba7b1db 60c75703 e38d997f
    c9fa2bce 06b8b96d 00948d38 f8022100 c311a67a a1740b09 79f1e8bb b3fe7ed9 2f965c12 57360dd9 2b3b1ac0 48cae6ca", "
    14fefd00 00000000 00000500 0101"]
  server12 := ["
    16fefd00 00000000 00000000 6c020000 60000000 00000000 60fefd6b 348fe43e 3161a863 116268d1 82008713 36d34704 2285af44
    4f574e47 52440120 1a1d1803 9a24df04 21681713 b525ce53 e05c1297 b73ce468 08b6b547 aec571a9 cca90000 18001700 00ff0100
    0100000b 00020100 000e0005 00020001 00", "
    16fefd00 00000000 00000101 2b0b0001 1f000100 00000001 1f00011c 00011930 82011530 81bca003 02010202 087cd082 eeccd5c6
    12300a06 082a8648 ce3d0403 02301131 0f300d06 03550403 0c065765 62525443 301e170d 32363132 32393035 30303230 5a170d32
    37303132 39303530 3032305a 3011310f 300d0603 5504030c 06576562 52544330 59301306 072a8648 ce3d0201 06082a86 48ce3d03
    01070342 000450de 0c4959ad b4027aa3 5172dd8a c3274cd9 5304ca38 cf611432 b989faed f14a9ad4 c7f9b227 d4568939 59f44442
    3eb5ede4 f1f265c9 1c1588f8 57b475a9 b57a300a 06082a86 48ce3d04 03020348 00304502 203cb264 2891e8fe 9e41fc8e bdb9a91f
    cd4fa271 eef54b2f 7e28b806 c6322809 56022100 82b99ed0 6dcf014d 7ed6e802 5381da31 a5e8980b 1a7d3adc 956231e9 77fc92b3", "
    16fefd00 00000000 00000200 7a0c0000 6e000200 00000000 6e03001d 200faa60 16a066bd d4251ecb bcbf3537 0eb3f8d1 ba98d4cf
    791b17e5 5f7686ea 3a040300 46304402 2003420a 1078ba8b 38173102 a5478380 70460dbf e803b90d 22068cae aae9e964 56022049
    e9a0de48 06ab86bb f4a13ef2 a183e0d1 577deb74 db73a24b ec9daea2 d4ef8c", "
    16fefd00 00000000 00000300 250d0000 19000300 00000000 19020140 00120403 08040401 05030805 05010806 06010201 0000", "
    16fefd00 00000000 00000400 0c0e0000 00000400 00000000 00", "
    14fefd00 00000000 00000500 0101"]
  client13 := ["
    16feff00 00000000 00000004 a3010005 85000000 00000004 97fefde8 ca3e225b 247492fd 25216f05 25c0c312 ec4e8bf9 444b8828
    64f59d70 81e3dc00 00001c13 01130213 03c02bc0 2fcca9cc a8c009c0 13c00ac0 14009c00 2f003501 00053f00 3304ea04 e811ec04
    c0f6d87b b58ac1d3 e2cec1d5 4d57a4c1 bee59045 67525936 aeacd986 3fb56f2a 37057365 ce44817d a16131e5 d63c4201 921b4333
    90b346d1 9c6fd784 8a726643 ca67cdd6 615f8ea5 990a644d 0fe19d5f ba740c6c 395d8034 442370fd 340bdac9 95d2c16c 1e804961
    07a87878 13315a14 2b85b63e 2ac21167 5d8a87a8 6a609669 c52955b9 c45553ba 52994ac7 40c98ce7 7031ab0f b1977621 e46ef2b3
    8e081baf 5a411943 1b4d7364 9e0fcb4a d3dc8b03 1488b2e4 af9ed29a f83c6cfb bb2f0d95 59969286 7065c6d3 56a1e957 0ce9b8c6
    4f720f4d 5782aed6 51abea10 2c51639a 9195b5dc 4376a77a f9ebbab4 7728c648 0a5b3c21 9bd9b125 8ab5b103 01b989ac e8ac3084
    a8418b23 589430bc e746a09d 959070e5 73917a1f 06c81b7b 81853203 632df527 1d3acb05 2612130b 26c28bae c1a4029c 49997368
    4c42f8bd 4906394b f55432db 58784b4e e8800d81 cc250a37 9e6a773b 9d242713 0ab0a813 4634295a b5940fb9 a276f727 cc036c95
    4cd224f5 c22926cc 52545b0c 04f13e12 266074e1 5ba6fc82 cb9796c8 6b9895a5 c24cc5b4 b4fc3ec6 872ba664 b12277c9 bb8276a3
    8102024a 42d4cb4c 943779f4 692c18f2 74e2da59 5d413c93 d80bfad8 4760044a 87953756 591a1fe0 17c80a26 db455db3 f4941a59
    a1d583ad d14133bc abc53b2c 57bfba2a b7d72365 897d3d82 4c437213 e3f8c19a ea20d9fa c5f72731 02855cd4 e8069ed9 4c1ca937
    73e750a5 92ac0983 ba85164f da139e72 ec35ae12 6bb78398 7f400c0e 371314fa 730414a1 eb1cc643 1a1d1d20 ba69a69c 71843a6f
    605bd629 63c71501 d20660b9 4a612837 7493c334 d5498bd1 b3102087 05bb25c2 e6143bcc 2c1ea043 08d7936e 79b23ea0 c48f1d98
    8d892b7b d1d5711d e8bdd8d4 13324515 f85276a2 394f2f01 4e5ef9a8 b83707f9 f22c39fb 4527a39a 78a2410a bb002c04 398d3874
    4885318c 6a1367f9 9c1c202d d03a8eb1 5387c548 498363c8 5e04cf6a d8bd2815 3419a2af 59c0c484 8bc1e9ac 6fed6c08 6a01070a
    fb1a65ba 627e5905 45c55f36 e7415024 2ae619c9 ab700f7d 36821201 8e74fc8e 0813c9a4 64829ae6 b975e7a9 b0822ede cc2fed01
    955d8490 29b449cf a15e0c54 6527f18c 8b8ac55a 595bbff4 cec498af f1375a40 175025bb 1b06e028 9038029c 2601e29a 6e066376
    e4211bb7 e231877c 0173e1b4 c64302d9 a096166c 086de376 2790bf4f 83af0525 790c2819 fca8bbb7 64846c27 a66a3b95 196a0a34
    bac147ba 7988c331 d89022e6 91bc4c94 37ab4220 b5e53e88 9726a062 6167bb48 1bd99c10 826f853c 1050917a dbb8cd40 58c3acfc
    4f55e735 01cc64de 6323662a 324753ad 074269df 96446569 1848bcc0 e1983eaa 05220ea6 11736453 8fa0481f ca986222 95989879
    8c018ad2 93cea404 ad8a537f 18754f53 868022c6 0f447646 958a7dc6 300da5c9 bb6f8501 38c600dc 8453d13c 399375c3 5eb90061
    4698106c 7f10f965 49c38945 3747d0db b05a62c8 d7d5bebf b694f817 b1b4b6ba 04a50335 227510c0 7ad2789a 0b0bc011 514b8446
    7f036c07", "
    16feff00 00000000 00000100 fa010005 85000000 04970000 eef1dacb e8948006 d93d8508 55f43186 330409e8 32b17fb4 60e730a6
    26961101 0807e09c 35b39cb7 ea6164d2 d57aa902 06bb5819 59c64012 f39988a0 3cfacfba 3c2052da cfb317ec 84cce10e a6f04804
    6a2e732f 6503d4e7 ddccb8ef 898edfc8 041b0a6a 0611ecf6 00b04e72 19573aa5 0837480c 45e5ef9e 166b001d 00207628 df2f01ef
    db05f379 1f6e790c a056fcd5 835e4cd3 ea0903de 173d9ed6 d969ff01 00010000 17000000 2b000504 fefcfefd 000d0014 00120403
    08040401 05030805 05010806 06010201 002d0002 0101000e 00090006 00010008 00070000 0a000a00 0811ec00 1d001700 18000b00
    020100"]
  server13 := ["
    16fefd00 00000000 00000004 a2020004 96000000 00000004 96fefd63 3a5d66a6 618c95fc bfdd51ce 18fdec99 7c1ca0c0 10c275fd
    0dbada28 a96cb600 13010004 6e003304 6411ec04 60a557db a88fd521 1cc0da8f e6984917 688741fc 49280e41 5e527850 a25875a4
    adcbbf44 097c8c9d 2fbb9901 a412a26f 0a2a4f39 0a0118c3 e16dcdd7 66206321 ecff8c26 206af5df 4cd84e42 1deaf82c e0334f8e
    3cde4d2f 95086505 78f6c5d5 0d6611a0 4f5b4c53 6b539e37 73fb943f f6e49bb6 591f57cc bdee4484 bd202880 69b42869 ef2ffc85
    3b10e5fe 3133c473 20b7cd52 cc52648d fc13ddc8 ac9d55dd ee17aef5 2b567703 c59c2bc2 a8184588 d7d70eb5 2b3ca690 caee6303
    3df26638 63ac5947 90e4c629 00df18af d235c0b9 b6fb0682 792e4cea eb2bcd65 ec3a721f 9e559f6f da30b146 91c0b312 e40de23f
    df3e1775 6750b38a e9453a92 5b2ac2b0 435ddd9b 92408fcb 94ceef7e 4c3cdd1e 9654a6c9 621a513a ac60b837 f8efdbbb df068046
    50b7b1bb 6c1da339 93d4f7e8 7ea5afce d8cd7a1e 3aa1b9ed 09bf0351 85a76ff7 dbb65766 86db28d3 be7c7e75 ca8b235a be3ca377
    604c2fc0 9029e6d4 01959548 760007f2 53cd2780 91637374 fd80855e 5b738050 16396bd0 eac930de 1683ef3e 33788acf ebe15584
    7804ff5f 4048d85a 77180a76 487ca35b c6aff909 ad8037f6 3f7b1c5f c5d41366 c0a6b609 a701247f c20851d0 0975355f 4e85acd9
    ab3cb258 bbc6de8f af4b69fb 2603f4fe cbbf70d2 7b03e2b6 43730e47 6052cd61 c5fcc646 543b299c 247ad1b4 fa1afe0d 5675755b
    620b8128 35b24680 c51e3394 7729442d 62b0a96e 05b0ee51 10074ac4 2925ccd7 23a57d8f dd361da5 9b2cbead 29f2ea05 213b8e81
    39621df0 0f0493b6 090905b3 a6b89868 bde8d540 9031aa19 2213dcbf 1d622f19 13832e61 f40ecbe3 c052f361 c7321676 8f1a25ae
    67cec582 2d720dce a84f1b1d abf7f6f9 8c81aaea d9cded9d efe2ec4b aaa8708d 43027727 c404bd21 99bf332a 1f4a1972 9866993d
    1a26b3ef e97cac9f ba254a98 140d5c9a 638b7c32 e60d66d1 abab54d8 a0111da6 91195495 354bb6a6 09effa82 3345973c 9de6be5f
    5d10fc84 6f0b1608 66a649c1 c01ddb54 52f51bb5 6deef6fe cd22df83 9062fd5b c48ffa8f dc3f405d 9d4a83fe 61860ea1 1dc70b76
    9054790f b69c3cc5 f61748c8 7fd0ad87 794597be e2b52cb3 3bfff30a 87782d41 7c8a7be5 9bd200f3 7b81d594 5f183411 b372e3a4
    856686b3 0a989abc d499ef96 b4d752ff a95e8f24 0ad89c8e 05813198 afd38c14 d654d6bd 3fad7ad8 ed30e338 89dc2e80 1df4fccc
    0c4fa184 723fb3f0 3c245029 580103fb 8f6605f9 1b8d390c 9ae8a79b 8c265f6f 4b105542 06dd8e57 10af5f6b bd757fb9 7e144239
    39debf0d be9c83b3 e0bf24b2 ea31b555 91e90bd1 0caa568e f4a948e1 0bf4416e 4d87aa23 ff1b7578 05591aeb a588e948 32af4eaf
    44e711d7 0f711967 38f049cd 7e64ceaf 166ddc67 27f1e568 e8bfd081 5a8d8ace 5e6e3728 1d3d795b 230b410c 4d434abe c505754e
    435b7042 f23bb8eb 6a7bc0dc 6e4664aa f49230fc c9cfa354 dbfd92b6 367b7653 26fd73d2 d02dda56 b9d36eb3 b5f6f5ad 71d39331
    057098ae b8779974 16634672 fd2d8401 0256ec60 095076cd d2c8dad2 31a2b392 83d209e6 3df8acdb c17884f7 d89121eb 58002b00
    02fefc"]
  offer := [
    "v=0",
    "o=- 3755251976929597770 2 IN IP4 127.0.0.1",
    "s=-",
    "t=0 0",
    "a=group:BUNDLE 0 1 2",
    "a=extmap-allow-mixed",
    "a=msid-semantic: WMS",
    "m=audio 9 UDP/TLS/RTP/SAVPF 111 63 9 0 8 13 110 126",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:rfDl",
    "a=ice-pwd:bio7mYCBqZ0IYzEqzctrvTq1",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 8B:A5:ED:AD:86:EA:22:68:7A:7B:AB:B1:46:E0:06:28:FC:0C:83:58:7E:45:CA:81:42:59:EE:FA:18:3A:05:6\
      E",
    "a=setup:actpass",
    "a=mid:0",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=sendrecv",
    "a=msid:- 8fd1e413-9575-4e05-8842-c065e0a48b38",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:111 opus/48000/2",
    "a=rtcp-fb:111 transport-cc",
    "a=fmtp:111 minptime=10;useinbandfec=1",
    "a=rtpmap:63 red/48000/2",
    "a=fmtp:63 111/111",
    "a=rtpmap:9 G722/8000",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:13 CN/8000",
    "a=rtpmap:110 telephone-event/48000",
    "a=rtpmap:126 telephone-event/8000",
    "a=ssrc:4063904148 cname:pG7rihAJeHC82KA4",
    "a=ssrc:4063904148 msid:- 8fd1e413-9575-4e05-8842-c065e0a48b38",
    "m=video 9 UDP/TLS/RTP/SAVPF 96 97 102 103 104 107 108 109 114 115 116 117 39 40 45 46 98 99 100 101 118 119 120",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:rfDl",
    "a=ice-pwd:bio7mYCBqZ0IYzEqzctrvTq1",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 8B:A5:ED:AD:86:EA:22:68:7A:7B:AB:B1:46:E0:06:28:FC:0C:83:58:7E:45:CA:81:42:59:EE:FA:18:3A:05:6\
      E",
    "a=setup:actpass",
    "a=mid:1",
    "a=extmap:14 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:13 urn:3gpp:video-orientation",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:5 http://www.webrtc.org/experiments/rtp-hdrext/playout-delay",
    "a=extmap:6 http://www.webrtc.org/experiments/rtp-hdrext/video-content-type",
    "a=extmap:7 http://www.webrtc.org/experiments/rtp-hdrext/video-timing",
    "a=extmap:8 http://www.webrtc.org/experiments/rtp-hdrext/color-space",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:10 urn:ietf:params:rtp-hdrext:sdes:rtp-stream-id",
    "a=extmap:11 urn:ietf:params:rtp-hdrext:sdes:repaired-rtp-stream-id",
    "a=sendrecv",
    "a=msid:- 8d4b36cd-b48a-43a9-9e11-236a0c8b0344",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:96 VP8/90000",
    "a=rtcp-fb:96 goog-remb",
    "a=rtcp-fb:96 transport-cc",
    "a=rtcp-fb:96 ccm fir",
    "a=rtcp-fb:96 nack",
    "a=rtcp-fb:96 nack pli",
    "a=rtpmap:97 rtx/90000",
    "a=fmtp:97 apt=96",
    "a=rtpmap:102 H264/90000",
    "a=rtcp-fb:102 goog-remb",
    "a=rtcp-fb:102 transport-cc",
    "a=rtcp-fb:102 ccm fir",
    "a=rtcp-fb:102 nack",
    "a=rtcp-fb:102 nack pli",
    "a=fmtp:102 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=42001f",
    "a=rtpmap:103 rtx/90000",
    "a=fmtp:103 apt=102",
    "a=rtpmap:104 H264/90000",
    "a=rtcp-fb:104 goog-remb",
    "a=rtcp-fb:104 transport-cc",
    "a=rtcp-fb:104 ccm fir",
    "a=rtcp-fb:104 nack",
    "a=rtcp-fb:104 nack pli",
    "a=fmtp:104 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=42001f",
    "a=rtpmap:107 rtx/90000",
    "a=fmtp:107 apt=104",
    "a=rtpmap:108 H264/90000",
    "a=rtcp-fb:108 goog-remb",
    "a=rtcp-fb:108 transport-cc",
    "a=rtcp-fb:108 ccm fir",
    "a=rtcp-fb:108 nack",
    "a=rtcp-fb:108 nack pli",
    "a=fmtp:108 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=42e01f",
    "a=rtpmap:109 rtx/90000",
    "a=fmtp:109 apt=108",
    "a=rtpmap:114 H264/90000",
    "a=rtcp-fb:114 goog-remb",
    "a=rtcp-fb:114 transport-cc",
    "a=rtcp-fb:114 ccm fir",
    "a=rtcp-fb:114 nack",
    "a=rtcp-fb:114 nack pli",
    "a=fmtp:114 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=42e01f",
    "a=rtpmap:115 rtx/90000",
    "a=fmtp:115 apt=114",
    "a=rtpmap:116 H264/90000",
    "a=rtcp-fb:116 goog-remb",
    "a=rtcp-fb:116 transport-cc",
    "a=rtcp-fb:116 ccm fir",
    "a=rtcp-fb:116 nack",
    "a=rtcp-fb:116 nack pli",
    "a=fmtp:116 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=4d001f",
    "a=rtpmap:117 rtx/90000",
    "a=fmtp:117 apt=116",
    "a=rtpmap:39 H264/90000",
    "a=rtcp-fb:39 goog-remb",
    "a=rtcp-fb:39 transport-cc",
    "a=rtcp-fb:39 ccm fir",
    "a=rtcp-fb:39 nack",
    "a=rtcp-fb:39 nack pli",
    "a=fmtp:39 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=4d001f",
    "a=rtpmap:40 rtx/90000",
    "a=fmtp:40 apt=39",
    "a=rtpmap:45 AV1/90000",
    "a=rtcp-fb:45 goog-remb",
    "a=rtcp-fb:45 transport-cc",
    "a=rtcp-fb:45 ccm fir",
    "a=rtcp-fb:45 nack",
    "a=rtcp-fb:45 nack pli",
    "a=fmtp:45 level-idx=5;profile=0;tier=0",
    "a=rtpmap:46 rtx/90000",
    "a=fmtp:46 apt=45",
    "a=rtpmap:98 VP9/90000",
    "a=rtcp-fb:98 goog-remb",
    "a=rtcp-fb:98 transport-cc",
    "a=rtcp-fb:98 ccm fir",
    "a=rtcp-fb:98 nack",
    "a=rtcp-fb:98 nack pli",
    "a=fmtp:98 profile-id=0",
    "a=rtpmap:99 rtx/90000",
    "a=fmtp:99 apt=98",
    "a=rtpmap:100 VP9/90000",
    "a=rtcp-fb:100 goog-remb",
    "a=rtcp-fb:100 transport-cc",
    "a=rtcp-fb:100 ccm fir",
    "a=rtcp-fb:100 nack",
    "a=rtcp-fb:100 nack pli",
    "a=fmtp:100 profile-id=2",
    "a=rtpmap:101 rtx/90000",
    "a=fmtp:101 apt=100",
    "a=rtpmap:118 red/90000",
    "a=rtpmap:119 rtx/90000",
    "a=fmtp:119 apt=118",
    "a=rtpmap:120 ulpfec/90000",
    "a=ssrc-group:FID 2848489949 2268707615",
    "a=ssrc:2848489949 cname:pG7rihAJeHC82KA4",
    "a=ssrc:2848489949 msid:- 8d4b36cd-b48a-43a9-9e11-236a0c8b0344",
    "a=ssrc:2268707615 cname:pG7rihAJeHC82KA4",
    "a=ssrc:2268707615 msid:- 8d4b36cd-b48a-43a9-9e11-236a0c8b0344",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=ice-ufrag:rfDl",
    "a=ice-pwd:bio7mYCBqZ0IYzEqzctrvTq1",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 8B:A5:ED:AD:86:EA:22:68:7A:7B:AB:B1:46:E0:06:28:FC:0C:83:58:7E:45:CA:81:42:59:EE:FA:18:3A:05:6\
      E",
    "a=setup:actpass",
    "a=mid:2",
    "a=sctp-port:5000",
    "a=max-message-size:262144"]
  answer := [
    "v=0",
    "o=- 856142537665566067 2 IN IP4 127.0.0.1",
    "s=-",
    "t=0 0",
    "a=group:BUNDLE 0 1 2",
    "a=extmap-allow-mixed",
    "a=msid-semantic: WMS",
    "m=audio 9 UDP/TLS/RTP/SAVPF 111 63 9 0 8 13 110 126",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:4TKD",
    "a=ice-pwd:Lk5EnDPW5FQbi/biQ9o6qDIZ",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 EA:71:92:AB:B6:87:B8:4D:8C:B2:17:CD:51:2C:5C:8D:32:23:1F:5F:C2:D7:C7:E1:41:C4:48:46:3D:FF:8A:F\
      2",
    "a=setup:active",
    "a=mid:0",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=recvonly",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:111 opus/48000/2",
    "a=rtcp-fb:111 transport-cc",
    "a=fmtp:111 minptime=10;useinbandfec=1",
    "a=rtpmap:63 red/48000/2",
    "a=fmtp:63 111/111",
    "a=rtpmap:9 G722/8000",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:13 CN/8000",
    "a=rtpmap:110 telephone-event/48000",
    "a=rtpmap:126 telephone-event/8000",
    "m=video 9 UDP/TLS/RTP/SAVPF 96 97 102 103 104 107 108 109 114 115 116 117 39 40 45 46 98 99 100 101 118 119 120",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:4TKD",
    "a=ice-pwd:Lk5EnDPW5FQbi/biQ9o6qDIZ",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 EA:71:92:AB:B6:87:B8:4D:8C:B2:17:CD:51:2C:5C:8D:32:23:1F:5F:C2:D7:C7:E1:41:C4:48:46:3D:FF:8A:F\
      2",
    "a=setup:active",
    "a=mid:1",
    "a=extmap:14 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:13 urn:3gpp:video-orientation",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:5 http://www.webrtc.org/experiments/rtp-hdrext/playout-delay",
    "a=extmap:6 http://www.webrtc.org/experiments/rtp-hdrext/video-content-type",
    "a=extmap:7 http://www.webrtc.org/experiments/rtp-hdrext/video-timing",
    "a=extmap:8 http://www.webrtc.org/experiments/rtp-hdrext/color-space",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:10 urn:ietf:params:rtp-hdrext:sdes:rtp-stream-id",
    "a=extmap:11 urn:ietf:params:rtp-hdrext:sdes:repaired-rtp-stream-id",
    "a=recvonly",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:96 VP8/90000",
    "a=rtcp-fb:96 goog-remb",
    "a=rtcp-fb:96 transport-cc",
    "a=rtcp-fb:96 ccm fir",
    "a=rtcp-fb:96 nack",
    "a=rtcp-fb:96 nack pli",
    "a=rtpmap:97 rtx/90000",
    "a=fmtp:97 apt=96",
    "a=rtpmap:102 H264/90000",
    "a=rtcp-fb:102 goog-remb",
    "a=rtcp-fb:102 transport-cc",
    "a=rtcp-fb:102 ccm fir",
    "a=rtcp-fb:102 nack",
    "a=rtcp-fb:102 nack pli",
    "a=fmtp:102 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=42001f",
    "a=rtpmap:103 rtx/90000",
    "a=fmtp:103 apt=102",
    "a=rtpmap:104 H264/90000",
    "a=rtcp-fb:104 goog-remb",
    "a=rtcp-fb:104 transport-cc",
    "a=rtcp-fb:104 ccm fir",
    "a=rtcp-fb:104 nack",
    "a=rtcp-fb:104 nack pli",
    "a=fmtp:104 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=42001f",
    "a=rtpmap:107 rtx/90000",
    "a=fmtp:107 apt=104",
    "a=rtpmap:108 H264/90000",
    "a=rtcp-fb:108 goog-remb",
    "a=rtcp-fb:108 transport-cc",
    "a=rtcp-fb:108 ccm fir",
    "a=rtcp-fb:108 nack",
    "a=rtcp-fb:108 nack pli",
    "a=fmtp:108 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=42e01f",
    "a=rtpmap:109 rtx/90000",
    "a=fmtp:109 apt=108",
    "a=rtpmap:114 H264/90000",
    "a=rtcp-fb:114 goog-remb",
    "a=rtcp-fb:114 transport-cc",
    "a=rtcp-fb:114 ccm fir",
    "a=rtcp-fb:114 nack",
    "a=rtcp-fb:114 nack pli",
    "a=fmtp:114 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=42e01f",
    "a=rtpmap:115 rtx/90000",
    "a=fmtp:115 apt=114",
    "a=rtpmap:116 H264/90000",
    "a=rtcp-fb:116 goog-remb",
    "a=rtcp-fb:116 transport-cc",
    "a=rtcp-fb:116 ccm fir",
    "a=rtcp-fb:116 nack",
    "a=rtcp-fb:116 nack pli",
    "a=fmtp:116 level-asymmetry-allowed=1;packetization-mode=1;profile-level-id=4d001f",
    "a=rtpmap:117 rtx/90000",
    "a=fmtp:117 apt=116",
    "a=rtpmap:39 H264/90000",
    "a=rtcp-fb:39 goog-remb",
    "a=rtcp-fb:39 transport-cc",
    "a=rtcp-fb:39 ccm fir",
    "a=rtcp-fb:39 nack",
    "a=rtcp-fb:39 nack pli",
    "a=fmtp:39 level-asymmetry-allowed=1;packetization-mode=0;profile-level-id=4d001f",
    "a=rtpmap:40 rtx/90000",
    "a=fmtp:40 apt=39",
    "a=rtpmap:45 AV1/90000",
    "a=rtcp-fb:45 goog-remb",
    "a=rtcp-fb:45 transport-cc",
    "a=rtcp-fb:45 ccm fir",
    "a=rtcp-fb:45 nack",
    "a=rtcp-fb:45 nack pli",
    "a=fmtp:45 level-idx=5;profile=0;tier=0",
    "a=rtpmap:46 rtx/90000",
    "a=fmtp:46 apt=45",
    "a=rtpmap:98 VP9/90000",
    "a=rtcp-fb:98 goog-remb",
    "a=rtcp-fb:98 transport-cc",
    "a=rtcp-fb:98 ccm fir",
    "a=rtcp-fb:98 nack",
    "a=rtcp-fb:98 nack pli",
    "a=fmtp:98 profile-id=0",
    "a=rtpmap:99 rtx/90000",
    "a=fmtp:99 apt=98",
    "a=rtpmap:100 VP9/90000",
    "a=rtcp-fb:100 goog-remb",
    "a=rtcp-fb:100 transport-cc",
    "a=rtcp-fb:100 ccm fir",
    "a=rtcp-fb:100 nack",
    "a=rtcp-fb:100 nack pli",
    "a=fmtp:100 profile-id=2",
    "a=rtpmap:101 rtx/90000",
    "a=fmtp:101 apt=100",
    "a=rtpmap:118 red/90000",
    "a=rtpmap:119 rtx/90000",
    "a=fmtp:119 apt=118",
    "a=rtpmap:120 ulpfec/90000",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=ice-ufrag:4TKD",
    "a=ice-pwd:Lk5EnDPW5FQbi/biQ9o6qDIZ",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 EA:71:92:AB:B6:87:B8:4D:8C:B2:17:CD:51:2C:5C:8D:32:23:1F:5F:C2:D7:C7:E1:41:C4:48:46:3D:FF:8A:F\
      2",
    "a=setup:active",
    "a=mid:2",
    "a=sctp-port:5000",
    "a=max-message-size:262144"]
  candidates := [
    "candidate:2491075102 1 udp 2113937151 192.0.2.1 38614 typ host generation 0 ufrag rfDl network-cost 999",
    "candidate:189862276 1 udp 2113937151 192.0.2.1 54352 typ host generation 0 ufrag 4TKD network-cost 999"]
  tls := some "
    16030106 fc010006 f8030321 4a98b116 1c18ce2c e173c77b 7d74ce74 a89ef2a9 d0d98a8e 179d34fb 91b7cd20 6d485741 6f602a28
    5ff0e96a a7a21bf3 b767d778 bca25b1d d4ec74ad 9a0cd63f 00201a1a 13011302 1303c02b c02fc02c c030cca9 cca8c013 c014009c
    009d002f 00350100 068fbaba 00000005 00050100 00000044 cd000500 03026832 0010000e 000c0268 32086874 74702f31 2e31fe0d
    00fa0000 01000165 0020694b 7bb362ab 467ad8e5 53aaeedf 23040a9f 0f212644 1fa5ed92 46b7754f 094500d0 483f1f6b 61ec9860
    af5e541a 716572f5 2cf6763f 852c19a5 ae3e08fa effa951f 61b6455b bb464cba 8adb797a d658a199 9e21f8d0 1aa822e0 7cfc71f7
    ad39354c 328c3a44 0d980c37 44ad45fe e264c4c8 e3b71e3e 46cb58e1 40910aaa 665c81e0 5ce29701 04d58dbf 0786f3ee 790fb8eb
    3f4905f7 e7a54d45 d5ea9ca5 b21bae4d ca6a8b2b 35814bc9 3088116f bf4df6d2 5c1c576b 2a3bc385 02095a46 4a9e6e73 e1917ea1
    95e9d67a 26447805 149bc76b 6f4a6e0a ce39f73f 84a2e3a1 c8877ee0 4fbf0dff 11a01b22 5ed31eb1 2da3ee78 00120000 00230000
    002b0007 06dada03 04030300 2d000201 01000000 10000e00 000b6578 616d706c 652e636f 6d003304 ef04ed8a 8a000100 11ec04c0
    258866a6 f993ef2c be69d35b 57b9160a d3659253 b0a9060b a3f5b020 d09b7660 6ee95c04 debb90f4 c5028e9c 306e999f 59465449
    01124d95 4a37624a 33510551 1310f5e4 86da4cb8 a7258894 db9b88fc 280c7463 76c37230 22958040 26bb330e c11934ec 661175e0
    15619271 52134937 82b2e45b be751195 41361570 9c2e0f62 8e6c1631 247a1350 541a2ada 02971920 32a21ea3 2c039f57 5800a506
    bed4a7de ec52333c 2063b334 b439bf5a 334299b9 3d557871 f3973f5f 7c0a5876 2af7240c d8f80d0c 060c56c2 3ca1172c 0099bb9f
    8456e990 9934f0cb fd9c5a5c fc4f29f9 6574e123 7b36839b 3a9b8e97 b7b831a6 a75572ca 7074b15b 46ad3601 ae4b162b 267e8f42
    7575c078 ae350f13 55ab04b1 5af7d8cb 41e78fc4 9a6c1a13 8a937b58 18b4c48f 47c7f882 6ecc7018 69a71d6d c654edc8 88c37884
    997086d1 c8aed4fc 34e9b99f dc564f0d 35cb8be9 12e104ce 8435a350 54132077 10f7029b fba26b9d 281a9a24 bac53a03 8c9c1710
    81525f05 4940038a aee22fe5 75adad74 ad086074 4b8ba808 91383de3 56e8205a 643cb730 e7a0660c b7dfe47b 83a26cc3 c03ba736
    439f018a c4d577ea 11901020 69cdf29c ac6a6a75 d18e1239 140724ab a90c9d69 a05f658c 8483811d 2cd393f5 836c3348 259d0a71
    f8000f9f a0aecdf8 841e4914 2b48611b 93a20687 65bcc631 24254755 002eeebb 71e63527 09844d8e 4a29054c 62c656cf 43f0329d
    bc771b5c c4368296 79d39128 e2ccf73a 2fb56615 4574b586 8086efb6 15749525 d1fa8b88 cb8508b7 8c985406 2e3b3b53 b493a2d4
    0ef8b298 b0039456 7c417966 0d36d141 6f18bcb3 412b3689 58907414 18d75441 71b4676c 514df608 31d47021 b8ce6140 71e0153d
    7edc5bca 606b9487 52ddd92d 29d442b0 2c91a6d4 27b1760a a0dc2b11 dca559c7 049424c5 a62967f7 85a59481 b0c0b1b1 e84c541c
    19caaa20 c535e737 c8726daa 05aa7e1c 1982d234 dc5b4a69 db17f6d8 a64be880 3e632e80 c81d844b af8ac67e ccb4afd6 b6b4f05c
    b36c56b7 b06aafae b2542fc1 9265b691 4f079b79 eb214866 2440ab2c bc01213f c988ad1a 99449aab 27801171 432fd0e7 894ec457
    476a0936 72709a11 3b8f6999 1a530d90 9cce9217 06d6fa37 984106c6 0191de40 a0cf3000 5ee8a611 f93bc1f1 73c12659 00a0ba85
    f4704d17 c7aa2578 96932950 25a5a133 ad5c5844 648ca74c f2ba79cc 4199d990 657cb36a f637d3b8 895daabc b3c15f42 a942d994
    4708d81d dc11b5a3 c4abaff6 635f0a62 32294b17 a93012e9 33c8a006 0fe09ad5 62909072 abd00b88 172065f3 b78ce716 8df64480
    aa9c480e 8971fad1 c264e606 4a70a34d da0db180 88c981b9 7d9456bd 493e8e69 5c91fcb9 1283697b 53a41cf0 5f2e11a4 f95a81ed
    b012ae58 84652168 62fc0fef d0b4c096 063346bc ae042922 4771f524 0d57cb3f ac975180 25c2a03a 5a81810d 35dab4d3 0a3ef291
    aa39422b 117b78d4 a5ba66c5 23a2d47b 9a599591 05702382 0fb6f0c6 1aa2327b 75012daa 4d57e57b 570442e9 6895da9a 7e247baf
    6a0a75b5 8a0436a8 a4fdc840 9ba9b033 aaace800 61b3933e dd8121cf a9883370 332351c7 b6f3317c 7891b332 9ea0c6cd 55d96ea3
    f662b0e8 a7b18a0e 064ecf7f 4f3d0c4d 6417740e 310006d6 667a1914 ba7725ca 2969591a ce114cd8 7d1f471f 1d2cfbaf d9b48ca0
    1560b9d7 9eae82de b464de79 8d4ef925 47fadc5c 001d0020 21c2c4ae 5a72634f 6940b82a a9bc02e4 dcb95b7f 82461011 37b5b67c
    d8fff02c 000a000c 000a8a8a 11ec001d 00170018 001b0003 02000200 0b000201 00000d00 1a0018da da090409 05090604 03080404
    01050308 05050108 06060100 170000ff 01000100 3a3a0001 00"

def firefox : Browser where
  name := "Firefox 162.0.2"
  client12 := ["
    16feff00 00000000 00000000 ed010000 e1000000 00000000 e1fefdd3 571cf09e c30fd4b6 f00d3579 fc29ee8f 1b8a8f49 ccddedab
    2e10650c adb9ac00 00001213 011303c0 2bc02fcc a9cca8c0 09c013c0 14010000 a5001700 00ff0100 0100000a 000e000c 001d11ec
    00170018 01000101 000b0002 01000010 00120010 06776562 72746308 632d7765 62727463 00330026 0024001d 0020af64 76596c50
    0875d989 d9e5e9d2 dadb1160 84b4a639 4a7fde7c c00d0827 3537002b 000706fe fcfefd03 03000d00 20001e04 03050306 03020308
    04080508 06040105 01060102 01040205 02060202 02001c00 02400100 0e000b00 08000700 08000100 0200", "
    16fefd00 00000000 00000101 5b0b0001 4f000100 00000001 4f00014c 00014930 82014530 81eca003 02010202 043fa8ea e4300a06
    082a8648 ce3d0403 02302b31 29302706 03550403 13206664 39666263 33323264 39623837 62383539 37636334 37313164 37356435
    6639301e 170d3236 31323239 30353030 32315a17 0d323730 31323930 35303032 315a302b 31293027 06035504 03132066 64396662
    63333232 64396238 37623835 39376363 34373131 64373564 35663930 59301306 072a8648 ce3d0201 06082a86 48ce3d03 01070342
    0004db63 232dbfc7 36914a3a 6d7607e3 182a0e7c c64ddc1f b033925e 50527587 3ebb7b92 fc8711b3 f5354e95 52c37298 055e20ea
    311a2907 66a2a61e 7a0820d0 dd19300a 06082a86 48ce3d04 03020348 00304502 2025d07b 217ef10f 803b1014 a964f12e 1ee051c8
    9c0d19da 7e728974 43f99fc3 60022100 e9198e4f 6592f77b a16662af 9829280d 81deced4 6d75d025 64634ca0 e3b77dc0", "
    16fefd00 00000000 00000200 2d100000 21000200 00000000 21200d49 d42fa7ff a37eb93b 42704b05 966fcda1 dca0d8ab 1f5224d7
    e44e20f7 c249", "
    16fefd00 00000000 00000300 580f0000 4c000300 00000000 4c040300 48304602 2100bf18 b50a2c54 0c83da66 794e647a f1e45162
    42428284 15d7d378 a94932f8 6ec70221 00d7d66a 68339544 813cd4dc 735489c9 59981acd 034b8e26 cca0f258 8756e964 bc", "
    14fefd00 00000000 00000400 0101"]
  server12 := ["
    16fefd00 00000000 00000000 6c020000 60000000 00000000 60fefd78 e6876a63 b95b296e e2cdf464 f2765f12 c9742803 7c207744
    4f574e47 52440120 bab5988d a27149de 33cd000c 4bd8a144 a8ab5501 abe8a378 21e8442d 4519e09d c02b0000 18ff0100 0100000b
    00020100 00170000 000e0005 00020007 00", "
    16fefd00 00000000 00000101 5c0b0001 50000100 00000001 5000014d 00014a30 82014630 81eda003 02010202 0500ffb0 2634300a
    06082a86 48ce3d04 0302302b 31293027 06035504 03132039 33393030 36383833 30643565 38653936 61353136 36373765 38353231
    34633230 1e170d32 36313232 39303530 3032315a 170d3237 30313239 30353030 32315a30 2b312930 27060355 04031320 39333930
    30363838 33306435 65386539 36613531 36363737 65383532 31346332 30593013 06072a86 48ce3d02 0106082a 8648ce3d 03010703
    4200041b c6634f4e 7222d75d b3202503 7e2abcd6 063cf898 3f12807b 6981374f 6103839c f6e54a87 4ee4cc31 e07ace92 00fc99ad
    d9e90a04 d5e44f80 9c2e81d0 f34f7330 0a06082a 8648ce3d 04030203 48003045 02203df0 d0300d49 ed2f5cd9 4ec46e74 e7833ca4
    4a9c103a e0975505 21ada5ef 9a480221 00d88569 1e93b12d fda967ef 6f67fc44 15a3254f 3d7c6e93 6091fadc e6f2fec6 f7", "
    16fefd00 00000000 00000200 7b0c0000 6f000200 00000000 6f03001d 20671d13 20b06664 693928d1 eae4353a 5c0aa056 cbfe3417
    29297b88 499e482f 5a040300 47304502 201d2788 2510c84a c4f06691 0d9743f5 f819d46c a848036d 269cb25f e2c0de41 1a022100
    f047c15c b6d31f50 02a45af1 ae9b92df ff0ea104 6fde5abc 5aba67f7 c2f7e156", "
    16fefd00 00000000 00000300 320d0000 26000300 00000000 26030140 02001e04 03050306 03020308 04080508 06040105 01060102
    01040205 02060202 020000", "
    16fefd00 00000000 00000400 0c0e0000 00000400 00000000 00", "
    14fefd00 00000000 00000500 0101"]
  client13 := ["
    16feff00 00000000 00000000 ed010000 e1000000 00000000 e1fefd98 b760d56f 7bcfca41 b83b2a47 acf9cbb5 44237c15 9b2ab9a0
    97bb17ec 587cca00 00001213 011303c0 2bc02fcc a9cca8c0 09c013c0 14010000 a5001700 00ff0100 0100000a 000e000c 001d11ec
    00170018 01000101 000b0002 01000010 00120010 06776562 72746308 632d7765 62727463 00330026 0024001d 0020d918 fee63a70
    b0604366 5d5088bc 2aab609d f404e6ac 16ad2a03 0aa23577 a934002b 000706fe fcfefd03 03000d00 20001e04 03050306 03020308
    04080508 06040105 01060102 01040205 02060202 02001c00 02400100 0e000b00 08000700 08000100 0200"]
  server13 := ["
    16fefd00 00000000 00000000 62020000 56000000 00000000 56fefd90 9fb63938 3f15ce3e 34db28a8 cb6faca9 0eaa70b4 62ee382a
    4c565ebb b4bbc500 13010000 2e003300 24001d00 203b882f 6a404c33 46653aed 694c1187 f7987c75 9ffba011 3c09ca81 a17c5447
    42002b00 02fefc"]
  offer := [
    "v=0",
    "o=mozilla...THIS_IS_SDPARTA-99.0 4835153193743731470 0 IN IP4 0.0.0.0",
    "s=-",
    "t=0 0",
    "a=extmap-allow-mixed",
    "a=fingerprint:sha-256 0A:E2:ED:3F:E0:A3:B8:C1:51:A1:40:A8:42:7C:7A:2A:34:92:E0:19:FA:B2:BA:F7:43:FD:18:E3:2F:C1:72:E\
      C",
    "a=group:BUNDLE 0 1 2",
    "a=ice-options:trickle",
    "a=msid-semantic:WMS *",
    "m=audio 9 UDP/TLS/RTP/SAVPF 109 9 0 8 101",
    "c=IN IP4 0.0.0.0",
    "a=sendrecv",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:2/recvonly urn:ietf:params:rtp-hdrext:csrc-audio-level",
    "a=extmap:3 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:7 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=fmtp:109 maxplaybackrate=48000;stereo=1;useinbandfec=1",
    "a=fmtp:101 0-15",
    "a=ice-pwd:54d56d1da8f38559b85031ff15d3bbca",
    "a=ice-ufrag:f42e2436",
    "a=mid:0",
    "a=msid:- {e9c3085b-310a-483b-8139-0e767c3974e8}",
    "a=rtcp-fb:109 transport-cc",
    "a=rtcp-fb:9 transport-cc",
    "a=rtcp-fb:0 transport-cc",
    "a=rtcp-fb:8 transport-cc",
    "a=rtcp-mux",
    "a=rtpmap:109 opus/48000/2",
    "a=rtpmap:9 G722/8000/1",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:101 telephone-event/8000/1",
    "a=setup:actpass",
    "a=ssrc:1042532436 cname:{ce79acae-76ae-4464-8888-ba7dab73c246}",
    "m=video 0 UDP/TLS/RTP/SAVPF 120 124 121 125 99 100 123 122 119",
    "c=IN IP4 0.0.0.0",
    "a=bundle-only",
    "a=sendrecv",
    "a=extmap:3 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:4 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:5 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:6/recvonly http://www.webrtc.org/experiments/rtp-hdrext/playout-delay",
    "a=extmap:7 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:8 urn:3gpp:video-orientation",
    "a=extmap:9/recvonly https://aomediacodec.github.io/av1-rtp-spec/#dependency-descriptor-rtp-header-extension",
    "a=fmtp:99 profile=0;level-idx=9;tier=0",
    "a=fmtp:120 max-fs=12288;max-fr=60",
    "a=fmtp:124 apt=120",
    "a=fmtp:121 max-fs=12288;max-fr=60",
    "a=fmtp:125 apt=121",
    "a=fmtp:100 apt=99",
    "a=fmtp:119 apt=122",
    "a=ice-pwd:54d56d1da8f38559b85031ff15d3bbca",
    "a=ice-ufrag:f42e2436",
    "a=mid:1",
    "a=msid:- {356c6cf0-33d5-4a05-ae25-9f52272ff031}",
    "a=rtcp-fb:120 nack",
    "a=rtcp-fb:120 nack pli",
    "a=rtcp-fb:120 ccm fir",
    "a=rtcp-fb:120 goog-remb",
    "a=rtcp-fb:120 transport-cc",
    "a=rtcp-fb:121 nack",
    "a=rtcp-fb:121 nack pli",
    "a=rtcp-fb:121 ccm fir",
    "a=rtcp-fb:121 goog-remb",
    "a=rtcp-fb:121 transport-cc",
    "a=rtcp-fb:99 nack",
    "a=rtcp-fb:99 nack pli",
    "a=rtcp-fb:99 ccm fir",
    "a=rtcp-fb:99 goog-remb",
    "a=rtcp-fb:99 transport-cc",
    "a=rtcp-fb:123 nack",
    "a=rtcp-fb:123 nack pli",
    "a=rtcp-fb:123 ccm fir",
    "a=rtcp-fb:123 goog-remb",
    "a=rtcp-fb:123 transport-cc",
    "a=rtcp-fb:122 nack",
    "a=rtcp-fb:122 nack pli",
    "a=rtcp-fb:122 ccm fir",
    "a=rtcp-fb:122 goog-remb",
    "a=rtcp-fb:122 transport-cc",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtpmap:120 VP8/90000",
    "a=rtpmap:124 rtx/90000",
    "a=rtpmap:121 VP9/90000",
    "a=rtpmap:125 rtx/90000",
    "a=rtpmap:99 AV1/90000",
    "a=rtpmap:100 rtx/90000",
    "a=rtpmap:123 ulpfec/90000",
    "a=rtpmap:122 red/90000",
    "a=rtpmap:119 rtx/90000",
    "a=setup:actpass",
    "a=ssrc:540066582 cname:{ce79acae-76ae-4464-8888-ba7dab73c246}",
    "a=ssrc:1177526330 cname:{ce79acae-76ae-4464-8888-ba7dab73c246}",
    "a=ssrc-group:FID 540066582 1177526330",
    "m=application 0 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=bundle-only",
    "a=sendrecv",
    "a=ice-pwd:54d56d1da8f38559b85031ff15d3bbca",
    "a=ice-ufrag:f42e2436",
    "a=mid:2",
    "a=setup:actpass",
    "a=sctp-port:5000",
    "a=max-message-size:1073741823"]
  answer := [
    "v=0",
    "o=mozilla...THIS_IS_SDPARTA-99.0 2406709523129571577 0 IN IP4 0.0.0.0",
    "s=-",
    "t=0 0",
    "a=extmap-allow-mixed",
    "a=fingerprint:sha-256 E1:C5:3B:E2:77:85:96:27:37:B6:36:1D:2B:8D:71:AF:94:F1:E8:B1:43:7F:70:B4:1D:15:EA:67:C4:11:0A:4\
      0",
    "a=group:BUNDLE 0 1 2",
    "a=ice-options:trickle",
    "a=msid-semantic:WMS *",
    "m=audio 9 UDP/TLS/RTP/SAVPF 109 9 0 8 101",
    "c=IN IP4 0.0.0.0",
    "a=recvonly",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:3 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:7 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap-allow-mixed",
    "a=fmtp:109 maxplaybackrate=48000;stereo=1;useinbandfec=1",
    "a=fmtp:101 0-15",
    "a=ice-pwd:17cea12586bf93fcc25f7930bc0ecf5e",
    "a=ice-ufrag:c5565d27",
    "a=mid:0",
    "a=rtcp-fb:109 transport-cc",
    "a=rtcp-fb:9 transport-cc",
    "a=rtcp-fb:0 transport-cc",
    "a=rtcp-fb:8 transport-cc",
    "a=rtcp-mux",
    "a=rtpmap:109 opus/48000/2",
    "a=rtpmap:9 G722/8000/1",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:101 telephone-event/8000/1",
    "a=setup:active",
    "a=ssrc:1429617099 cname:{e8bd8907-e2b4-48ae-81fd-450a85387071}",
    "m=video 9 UDP/TLS/RTP/SAVPF 120 124 121 125 99 100 123 122 119",
    "c=IN IP4 0.0.0.0",
    "a=recvonly",
    "a=extmap:3 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:4 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:5 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:7 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:8 urn:3gpp:video-orientation",
    "a=extmap-allow-mixed",
    "a=fmtp:99 profile=0;level-idx=9;tier=0",
    "a=fmtp:120 max-fs=12288;max-fr=60",
    "a=fmtp:124 apt=120",
    "a=fmtp:121 max-fs=12288;max-fr=60",
    "a=fmtp:125 apt=121",
    "a=fmtp:100 apt=99",
    "a=fmtp:119 apt=122",
    "a=ice-pwd:17cea12586bf93fcc25f7930bc0ecf5e",
    "a=ice-ufrag:c5565d27",
    "a=mid:1",
    "a=rtcp-fb:120 nack",
    "a=rtcp-fb:120 nack pli",
    "a=rtcp-fb:120 ccm fir",
    "a=rtcp-fb:120 goog-remb",
    "a=rtcp-fb:120 transport-cc",
    "a=rtcp-fb:121 nack",
    "a=rtcp-fb:121 nack pli",
    "a=rtcp-fb:121 ccm fir",
    "a=rtcp-fb:121 goog-remb",
    "a=rtcp-fb:121 transport-cc",
    "a=rtcp-fb:99 nack",
    "a=rtcp-fb:99 nack pli",
    "a=rtcp-fb:99 ccm fir",
    "a=rtcp-fb:99 goog-remb",
    "a=rtcp-fb:99 transport-cc",
    "a=rtcp-fb:123 nack",
    "a=rtcp-fb:123 nack pli",
    "a=rtcp-fb:123 ccm fir",
    "a=rtcp-fb:123 goog-remb",
    "a=rtcp-fb:123 transport-cc",
    "a=rtcp-fb:122 nack",
    "a=rtcp-fb:122 nack pli",
    "a=rtcp-fb:122 ccm fir",
    "a=rtcp-fb:122 goog-remb",
    "a=rtcp-fb:122 transport-cc",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtpmap:120 VP8/90000",
    "a=rtpmap:124 rtx/90000",
    "a=rtpmap:121 VP9/90000",
    "a=rtpmap:125 rtx/90000",
    "a=rtpmap:99 AV1/90000",
    "a=rtpmap:100 rtx/90000",
    "a=rtpmap:123 ulpfec/90000",
    "a=rtpmap:122 red/90000",
    "a=rtpmap:119 rtx/90000",
    "a=setup:active",
    "a=ssrc:3961265213 cname:{e8bd8907-e2b4-48ae-81fd-450a85387071}",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=sendrecv",
    "a=extmap-allow-mixed",
    "a=ice-pwd:17cea12586bf93fcc25f7930bc0ecf5e",
    "a=ice-ufrag:c5565d27",
    "a=mid:2",
    "a=setup:active",
    "a=sctp-port:5000",
    "a=max-message-size:1073741823"]
  candidates := [
    "candidate:0 1 UDP 2122252543 192.0.2.1 34842 typ host",
    "candidate:1 1 TCP 2105524479 192.0.2.1 9 typ host tcptype active",
    "candidate:0 2 UDP 2122252542 192.0.2.1 43277 typ host",
    "candidate:1 2 TCP 2105524478 192.0.2.1 9 typ host tcptype active",
    "candidate:0 1 UDP 2122252543 192.0.2.1 56525 typ host",
    "candidate:1 1 TCP 2105524479 192.0.2.1 9 typ host tcptype active"]
  tls := some "
    16030107 5a010007 560303ed 62d99476 8b9f7353 ecc78870 b41d85ab 6c6f1fef eb44f73f 62894681 9befa220 47a98216 8c17b629
    7c682fb7 27dbf87d 28940322 11fc4037 76d861a7 28c3b254 001e1301 13031302 c02bc02f cca9cca8 c02cc030 c013c014 009c009d
    002f0035 010006ef 0000000e 000c0000 096c6f63 616c686f 73740017 0000ff01 00010000 0a000c00 0a11ec00 1d001700 18001900
    0b000201 00002300 00001000 0e000c02 68320868 7474702f 312e3100 05000501 00000000 0022000a 00080403 05030603 02030012
    00000033 052f052d 11ec04c0 798714e7 383645ec 108925cb 89bc82ed abb7e366 06225394 d73b0754 e31753f0 a3f89841 b7e66790
    0291a5c7 403a880c e7b67ba7 583207d7 adfa6b69 37e3c8b4 904a3ada 28d7a292 0f86cbb4 2935b5ac 5348d8c1 87d82faa d8788ff6
    62824c71 5aa07df8 905bb840 3a18fb09 253358c9 ca67cbf4 6c53b521 1f10698a 50803235 ab5f0116 90444809 5517e83c 645dd6b8
    843c9233 a7b5f2aa 8dc9f944 8df664a0 ea802391 600f652c a14bb58a 0bad4347 afe3122b 6c5832c5 28330761 b63c1a8b 1f953ac4
    b2a777e6 c5cb6046 6e47b935 a74e601b 63c9e18c 8c30b0ce a6099903 0190b69b 67c31726 715da9d5 79cfe966 589a6d5f 8bb7bd88
    7a17a99c 70dc9205 6bc87dd2 400b5b19 59e8bfc1 fabd9c24 894cc25a 777cc24a e5a22d40 cc8a11bb a3f2cfd8 ea151955 19df71cc
    1d220a5b 125a5e92 3324faa3 b91816a1 7aaa0939 a3f6261d e5531a28 89ac321c 9e74c361 21a60907 2955f8c1 a07c727a 3cc16a8d
    1a9ca976 0a4dd7b7 5a9719c9 8bb6a937 0c085277 76c0439b e1b8a008 0f5e453d 62cc0b2b f0c5724a b6e631ae 1f86b57e 4a4cf833
    9fc8375e 36f45798 c7b86195 409a9b8f de785d34 5061267b 041a628b 8a891c77 d3109a62 619e0aba f4537343 a42ff8a6 279fc7b1
    0aeb636a f5745c17 17da104b e54531ff 23a6d13a 913c966d 4d360c17 832cb01b 9e6eb320 04aa1b14 4214862a ac6e7b2e 943b5839
    274d1ef1 65f8d275 f0a74094 0161ab78 264d5481 79815c49 4bbd6b04 0545d59c 23b07d95 f6c89d40 2c1e5194 0eb9a53c d27e23fc
    18aa080e 1f75590a 6668dce5 0bcf6142 09888154 d9756f0a 4a998631 bf2a19d8 c08d4a49 b3ab3356 b7a402ae 2a120ba9 b996ba3e
    3c60ceb2 d1636f69 40ecd59e aa03874b 57743680 7ea20b68 266aabbb a860236c a626950e e30aa9fb b068e23b c8202a5d 92c41932
    3923e525 a07770b1 2a01a74a 360855b3 6ef09bab a0a497eb c605d68c 72a7d8c9 78c1bad8 a0cb0557 57e36148 b0872eb2 3b078884
    867aa024 c27154a8 e805a0f7 9674c65e 2cd5987e 374a89ac b25573a5 22ca5b5e e361a112 54af30bb e339a912 816760d5 5cf2573a
    0b212876 fa38c291 0c2b3736 87520e0e 63b7d934 0376944e 9f78b374 e55f15f9 387aeb4b 7d78016a 10c40c6a 8ec64929 b7ab16a7
    5223469a 0ea1fa03 3cec18fa 7408ac48 0e9d22a4 04f17ccd 2a7ea579 40d213cd baaa1e75 16680f88 3a46422d 00a8ba25 034af51a
    cf99e129 1c174fb5 415c2cb8 4f773658 12f1527e d08d138c 05d324a0 8894176b 15b4ae5c 8253f7ae b1b20be4 72288db0 b24ccc31
    41ba3f4d 829ba137 36806184 73d54ce5 7c6be85a 19ed5451 71a27135 95360ff9 7130271b afc036c4 0ca3f152 3864b306 c3d697aa
    b475aa78 b7c66539 ecb95644 b14a3fc5 2cf58356 b35a0b0a 4595476a 83c9115e b14a5d83 b7891486 bb42a20e a0c565f5 b4130e1b
    6f1cf39f 98984008 56a03cd3 5c5ca4ae 6b131f2a 3a386959 8ba60826 1701729f 348b48a8 41b98933 12147138 b7880373 708ca498
    c599b0bb 1b09ccb9 572c2c47 93d42999 0bbbf4c5 271d9b1b f4c33e13 e7bbb1bc 1b4193ce 24eba364 92a6f630 2a80c3a3 8568bebc
    d57d7075 7070e20c 6c50217b a39b3e32 3ca379b1 2435fc61 c728168f 896b4d0d db82c3b9 85a66100 d1f716fe d6ca17f4 341fdcac
    9a64fa34 fa27838c 8c9c736c f75dea2b 5391f1fd 6069e2b1 7ef9e911 6b1b8f2b 001d0020 9a64fa34 fa27838c 8c9c736c f75dea2b
    5391f1fd 6069e2b1 7ef9e911 6b1b8f2b 00170041 045ed4f0 883ef1eb a980faec 455f6947 58b6487c 57ad79a6 fd417175 8d5c03bb
    c13d8994 a95ce6da afdfa208 530d4bc7 b96ef1db 963fcbb6 942d344f 1c61ac91 a5002b00 05040304 0303000d 00180016 04030503
    06030804 08050806 04010501 06010203 0201002d 00020101 001c0002 4001001b 00070600 01000200 03fe0d01 1a000001 0003fe00
    2080cee1 44e9563c 92ab0a18 2440f41b 7a9409c8 9ecc29b5 bea8a3f0 4bda734b da00f07f 6cb3e451 ebae3acb 3f4d86e8 1e6e7c24
    656be594 3bb02dd1 4345f63e 3917a4d2 7599f044 6bd4aeab c30d7908 6731fb54 83050da6 5813290d 7987f414 02aa50f1 6f175597
    96fe3bdb cc7559f0 6d138da0 95f8bc61 681ec433 cab576c0 508ca4cd 51a38967 b1956c23 7acf1e2f 390bd3d6 77b40ca8 9c46224e
    eae0105d 3ab4ef16 e9f139d1 41ed6fad a01754e7 ae1ce6f3 c1de3e2f 6cc481c4 48a3ef68 5b123676 a2185915 ba477e90 80d313e0
    5cd22383 65b4d281 f5c929bd 84f75a9a aba649af 390a5680 290904d5 41959a6d 0ac3944f 29347214 b692e558 66f696b2 ee674e8a
    a06aff11 f9ba7d13 ac83f294 ee87d2"

def webkit : Browser where
  name := "WebKit 2413, as Playwright builds it for Ubuntu 24.04"
  client12 := ["
    16feff00 00000000 00000000 cb010000 bf000000 00000000 bffefd6a e06aa9ff 7afd7eb5 8793d118 c2e4e1a7 3220f112 33946fa4
    38912495 43db6000 00001c13 01130213 03c02bc0 2fcca9cc a8c009c0 13c00ac0 14009c00 2f003501 00007900 0b000201 00001700
    00002b00 0504fefc fefd000a 00080006 001d0017 00180033 00260024 001d0020 a201a9b5 bf31664f 21c19309 eede38ef fd476c28
    59781fc3 1ded94ca 0a0ee140 000d0014 00120403 08040401 05030805 05010806 06010201 002d0002 0101000e 00090006 00010008
    000700ff 01000100", "
    16fefd00 00000000 00000101 2c0b0001 20000100 00000001 2000011d 00011a30 82011630 81bda003 02010202 0900dfec 179d2e51
    d502300a 06082a86 48ce3d04 03023011 310f300d 06035504 030c0657 65625254 43301e17 0d323631 32323930 35303032 335a170d
    32373031 32393035 30303233 5a301131 0f300d06 03550403 0c065765 62525443 30593013 06072a86 48ce3d02 0106082a 8648ce3d
    03010703 420004a1 66005bee a970fa52 74c3492f 898deb89 239e600e 524c33d8 65cfa091 83b6b556 da97e391 f1ea913d 05e980f4
    b0ed1351 1855d3cd 46621258 6b171dcc ea718330 0a06082a 8648ce3d 04030203 48003045 022100d0 9d740bbb 1b8b975d e016074f
    9ffdf19d da01a9ca 8f5b80d1 2ad7cffb 6d295d02 200d1d4d ceb08b4c bbebcc5c dce388cb 70456372 33e70c4f 4ab938a7 672cf707 02", "
    16fefd00 00000000 00000200 2d100000 21000200 00000000 21200e3c fc081215 5f8dcbd1 31e9f6e5 fa8d5341 f801aadd 1bdc2e0e
    1f7bb13d 6f5c", "
    16fefd00 00000000 00000300 560f0000 4a000300 00000000 4a040300 46304402 204060d5 f1f1330c c4c9525e ceb0815b eda9346c
    ebbebca0 37c0f49b 3ee81b5f 41022050 e378a97f 65f67aa7 d3b79d17 b9bdcaee 4a29b0e4 86473cea 06b5ecde 19799a", "
    14fefd00 00000000 00000400 0101"]
  server12 := ["
    16fefd00 00000000 00000000 6c020000 60000000 00000000 60fefd6b 348fe72e f301a6ba 099c4826 36873741 dcd2ac91 eb4ade44
    4f574e47 52440120 19a80993 4718dd3e f11f7055 5de20580 fbfb0a2a e3792185 bdbacd1e 6d6da1a3 cca90000 18001700 00ff0100
    0100000b 00020100 000e0005 00020001 00", "
    16fefd00 00000000 00000101 2b0b0001 1f000100 00000001 1f00011c 00011930 82011530 81bda003 02010202 0900e3b0 c72b4b68
    3a5e300a 06082a86 48ce3d04 03023011 310f300d 06035504 030c0657 65625254 43301e17 0d323631 32323930 35303032 335a170d
    32373031 32393035 30303233 5a301131 0f300d06 03550403 0c065765 62525443 30593013 06072a86 48ce3d02 0106082a 8648ce3d
    03010703 42000438 7736b504 d66ac10a bd3e6c5b a2111ab0 123a6138 aaacbf23 a0725d3b aed5f1d6 181a1ff6 fa36fd84 62caadfe
    43bf0f82 505b3804 72ea5928 ccb4638a 59978430 0a06082a 8648ce3d 04030203 47003044 02205a88 2761e23f c8a94574 12dcdacd
    2c16791f dac56159 a4bdbd6f fa573ac6 f3a80220 612499ba 9ce698d0 418dba54 87ebcd25 1f6eea89 5f55f845 1266b39b 371941de", "
    16fefd00 00000000 00000200 7b0c0000 6f000200 00000000 6f03001d 200713c9 3322ebd7 2aacabb0 ad984555 5af57f16 8edf794f
    d8974035 7e206fb3 3f040300 47304502 21009d89 17bd4f2b aad5bf24 79ebaa1d eec8e993 7a423027 f93883d1 f8e4f1be aad60220
    5c8a1679 773eecc5 838e7e90 9a3f3085 3f1a19b8 2d3ab683 ff9432a7 e48e4cea", "
    16fefd00 00000000 00000300 250d0000 19000300 00000000 19020140 00120403 08040401 05030805 05010806 06010201 0000", "
    16fefd00 00000000 00000400 0c0e0000 00000400 00000000 00", "
    14fefd00 00000000 00000500 0101"]
  client13 := ["
    16feff00 00000000 00000000 cb010000 bf000000 00000000 bffefd66 bdedafc8 8ae2267f 9035e141 e88e4cfc 15f80a67 125b5de1
    9d57697a 194fdd00 00001c13 01130213 03c02bc0 2fcca9cc a8c009c0 13c00ac0 14009c00 2f003501 00007900 33002600 24001d00
    20a2f479 7c6317a3 8a355fa1 f99559b9 4451a6bd f74fb6a9 0fc6d6ee e04125fb 28000e00 09000600 01000800 0700002b 000504fe
    fcfefdff 01000100 002d0002 0101000d 00140012 04030804 04010503 08050501 08060601 0201000a 00080006 001d0017 00180017
    0000000b 00020100"]
  server13 := ["
    16fefd00 00000000 00000000 62020000 56000000 00000000 56fefdae da623e13 6a4ae276 5e4173af f0217394 9439d238 727e9bc0
    b9aba71e 4db32b00 13010000 2e003300 24001d00 20acfde0 25402a90 a62c814a 7f72456b 27226b3f 5e89c570 e6a348f1 628b8660
    7b002b00 02fefc"]
  offer := [
    "v=0",
    "o=- 2896007361081465138 2 IN IP4 127.0.0.1",
    "s=-",
    "t=0 0",
    "a=group:BUNDLE 0 2",
    "a=extmap-allow-mixed",
    "a=msid-semantic: WMS",
    "m=audio 9 UDP/TLS/RTP/SAVPF 111 63 9 0 8 13 110 126",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:culY",
    "a=ice-pwd:uT4ab9/Y44QhdwqUd9yMy4Ai",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 03:2D:D0:52:DD:3E:25:7E:DC:7B:C5:32:8E:E5:40:5C:54:0E:F6:10:4F:E4:A7:DF:2E:B4:67:37:DF:33:A2:2\
      0",
    "a=setup:actpass",
    "a=mid:0",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=sendrecv",
    "a=msid:- 107ebecd-8e97-430c-8690-66fb0a65c020",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:111 opus/48000/2",
    "a=rtcp-fb:111 transport-cc",
    "a=fmtp:111 minptime=10;useinbandfec=1",
    "a=rtpmap:63 red/48000/2",
    "a=fmtp:63 111/111",
    "a=rtpmap:9 G722/8000",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:13 CN/8000",
    "a=rtpmap:110 telephone-event/48000",
    "a=rtpmap:126 telephone-event/8000",
    "a=ssrc:2938015964 cname:OKeAQQGMal+SXevA",
    "a=ssrc:2938015964 msid:- 107ebecd-8e97-430c-8690-66fb0a65c020",
    "m=video 0 UDP/TLS/RTP/SAVPF 0",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:Wvvm",
    "a=ice-pwd:WOemGpETqRFzDAexFmAUDstr",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 03:2D:D0:52:DD:3E:25:7E:DC:7B:C5:32:8E:E5:40:5C:54:0E:F6:10:4F:E4:A7:DF:2E:B4:67:37:DF:33:A2:2\
      0",
    "a=setup:actpass",
    "a=mid:1",
    "a=extmap:14 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:13 urn:3gpp:video-orientation",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:5 http://www.webrtc.org/experiments/rtp-hdrext/playout-delay",
    "a=extmap:6 http://www.webrtc.org/experiments/rtp-hdrext/video-content-type",
    "a=extmap:7 http://www.webrtc.org/experiments/rtp-hdrext/video-timing",
    "a=extmap:8 http://www.webrtc.org/experiments/rtp-hdrext/color-space",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:10 urn:ietf:params:rtp-hdrext:sdes:rtp-stream-id",
    "a=extmap:11 urn:ietf:params:rtp-hdrext:sdes:repaired-rtp-stream-id",
    "a=sendrecv",
    "a=msid:- dfaa95ca-a127-4899-90a5-37b1df3d0345",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=ssrc:3112109048 cname:OKeAQQGMal+SXevA",
    "a=ssrc:3112109048 msid:- dfaa95ca-a127-4899-90a5-37b1df3d0345",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=ice-ufrag:culY",
    "a=ice-pwd:uT4ab9/Y44QhdwqUd9yMy4Ai",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 03:2D:D0:52:DD:3E:25:7E:DC:7B:C5:32:8E:E5:40:5C:54:0E:F6:10:4F:E4:A7:DF:2E:B4:67:37:DF:33:A2:2\
      0",
    "a=setup:actpass",
    "a=mid:2",
    "a=sctp-port:5000",
    "a=max-message-size:262144"]
  answer := [
    "v=0",
    "o=- 7505299342136534746 2 IN IP4 127.0.0.1",
    "s=-",
    "t=0 0",
    "a=group:BUNDLE 0 2",
    "a=extmap-allow-mixed",
    "a=msid-semantic: WMS",
    "m=audio 9 UDP/TLS/RTP/SAVPF 111 63 9 0 8 13 110 126",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:ymI4",
    "a=ice-pwd:CIxVJs3OSNwcB26G4AyLFexN",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 B8:4B:E1:1F:DE:14:F3:AE:21:DF:C4:9C:99:41:20:F7:56:06:A1:26:5D:50:D0:7A:50:A6:D9:6D:A5:83:26:4\
      C",
    "a=setup:active",
    "a=mid:0",
    "a=extmap:1 urn:ietf:params:rtp-hdrext:ssrc-audio-level",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=recvonly",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "a=rtpmap:111 opus/48000/2",
    "a=rtcp-fb:111 transport-cc",
    "a=fmtp:111 minptime=10;useinbandfec=1",
    "a=rtpmap:63 red/48000/2",
    "a=fmtp:63 111/111",
    "a=rtpmap:9 G722/8000",
    "a=rtpmap:0 PCMU/8000",
    "a=rtpmap:8 PCMA/8000",
    "a=rtpmap:13 CN/8000",
    "a=rtpmap:110 telephone-event/48000",
    "a=rtpmap:126 telephone-event/8000",
    "m=video 0 UDP/TLS/RTP/SAVPF 0",
    "c=IN IP4 0.0.0.0",
    "a=rtcp:9 IN IP4 0.0.0.0",
    "a=ice-ufrag:Bfa8",
    "a=ice-pwd:DsbN2QFt+S3/aHhh+RGTzvUy",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 B8:4B:E1:1F:DE:14:F3:AE:21:DF:C4:9C:99:41:20:F7:56:06:A1:26:5D:50:D0:7A:50:A6:D9:6D:A5:83:26:4\
      C",
    "a=setup:active",
    "a=mid:1",
    "a=extmap:14 urn:ietf:params:rtp-hdrext:toffset",
    "a=extmap:2 http://www.webrtc.org/experiments/rtp-hdrext/abs-send-time",
    "a=extmap:13 urn:3gpp:video-orientation",
    "a=extmap:3 http://www.ietf.org/id/draft-holmer-rmcat-transport-wide-cc-extensions-01",
    "a=extmap:5 http://www.webrtc.org/experiments/rtp-hdrext/playout-delay",
    "a=extmap:6 http://www.webrtc.org/experiments/rtp-hdrext/video-content-type",
    "a=extmap:7 http://www.webrtc.org/experiments/rtp-hdrext/video-timing",
    "a=extmap:8 http://www.webrtc.org/experiments/rtp-hdrext/color-space",
    "a=extmap:4 urn:ietf:params:rtp-hdrext:sdes:mid",
    "a=extmap:10 urn:ietf:params:rtp-hdrext:sdes:rtp-stream-id",
    "a=extmap:11 urn:ietf:params:rtp-hdrext:sdes:repaired-rtp-stream-id",
    "a=inactive",
    "a=rtcp-mux",
    "a=rtcp-rsize",
    "a=rtcp-xr:rcvr-rtt=all",
    "m=application 9 UDP/DTLS/SCTP webrtc-datachannel",
    "c=IN IP4 0.0.0.0",
    "a=ice-ufrag:ymI4",
    "a=ice-pwd:CIxVJs3OSNwcB26G4AyLFexN",
    "a=ice-options:trickle",
    "a=fingerprint:sha-256 B8:4B:E1:1F:DE:14:F3:AE:21:DF:C4:9C:99:41:20:F7:56:06:A1:26:5D:50:D0:7A:50:A6:D9:6D:A5:83:26:4\
      C",
    "a=setup:active",
    "a=mid:2",
    "a=sctp-port:5000",
    "a=max-message-size:262144"]
  candidates := [
    "candidate:1249763128 1 udp 2113937151 192.0.2.1 42418 typ host generation 0 ufrag culY network-cost 999",
    "candidate:3305975661 1 udp 2113937151 192.0.2.1 39355 typ host generation 0 ufrag ymI4 network-cost 999"]

def browsers : List Browser := [chromium, firefox, webkit]

end Net.Test.Browsers
