import ImportedProofs.Discv5ENRDecode.RISCV64.Program

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

inductive Block where
  | at0
  | at2
  | at28
  | at36
  | at48
  | at56
  | at60
  | at68
  | at76
  | at98
  | at102
  | at106
  | at132
  | at138
  | at152
  | at164
  | at172
  | at186
  | at202
  | at206
  | at214
  | at218
  | at222
  | at234
  | at238
  | at254
  | at268
  | at272
  | at276
  | at280
  | at282
  | at286
  | at306
  | at310
  | at314
  | at326
  | at334
  | at386
  | at396
  | at398
  | at404
  | at420
  | at444
  | at466
  | at472
  | at492
  | at498
  | at506
  | at512
  | at520
  | at524
  | at538
  | at544
  | at576
  | at582
  | at586
  | at594
  | at598
  | at602
  | at620
  | at628
  | at634
  | at642
  | at646
  | at660
  | at666
  | at708
  | at714
  | at718
  | at726
  | at730
  | at734
  | at752
  | at758
  | at760
  | at780
  | at788
  | at796
  | at806
  | at810
  | at814
  | at836
  | at842
  | at854
  | at858
  | at860
  | at872
  | at876
  | at894
  | at898
  | at934
  | at938
  | at944
  | at948
  | at966
  | at970
  | at986
  | at990
  | at992
  | at1000
  | at1004
  | at1006
  | at1032
  | at1034
  deriving DecidableEq, Repr

def Block.code (linked : LinkedImage) : Block → Code
  | .at0 =>
    [(0, .scalar 2 (.addi 2 2 (-128)))]
  | .at2 =>
    [(2, .scalar 2 (.store .double 1 2 0)),
     (4, .scalar 2 (.store .double 8 2 8)),
     (6, .scalar 2 (.store .double 9 2 16)),
     (8, .scalar 2 (.store .double 18 2 24)),
     (10, .scalar 2 (.store .double 19 2 32)),
     (12, .scalar 2 (.store .double 20 2 40)),
     (14, .scalar 2 (.store .double 21 2 48)),
     (16, .scalar 2 (.store .double 22 2 56)),
     (18, .scalar 2 (.store .double 23 2 64)),
     (20, .scalar 2 (.store .double 24 2 72)),
     (22, .scalar 2 (.store .double 25 2 80)),
     (24, .scalar 2 (.store .double 26 2 88)),
     (26, .scalar 2 (.store .double 27 2 96))]
  | .at28 =>
    [(28, .scalar 2 (.add 9 0 10)),
     (30, .scalar 2 (.add 18 0 11)),
     (32, .scalar 2 (.add 19 0 12)),
     (34, .scalar 2 (.addi 10 0 1))]
  | .at36 =>
    [(36, .scalar 4 (.load .double 5 18 0)),
     (40, .scalar 2 (.addi 17 0 5)),
     (42, .scalar 2 (.slli 17 17 11)),
     (44, .scalar 4 (.branch .ltu 5 17 962))]
  | .at48 =>
    [(48, .scalar 2 (.add 10 0 19)),
     (50, .scalar 2 (.addi 11 0 4096)),
     (52, .scalar 4 (.addi 11 11 (-888)))]
  | .at56 =>
    [(56, .hmac (.jal 1 (-920)))]
  | .at60 =>
    [(60, .scalar 4 (.load .double 5 9 16)),
     (64, .scalar 4 (.branch .eq 5 0 940))]
  | .at68 =>
    [(68, .scalar 4 (.addi 17 0 300)),
     (72, .scalar 4 (.branch .ltu 17 5 932))]
  | .at76 =>
    [(76, .scalar 4 (.load .double 20 9 8)),
     (80, .scalar 2 (.add 20 20 9)),
     (82, .scalar 4 (.addi 11 18 480)),
     (86, .scalar 2 (.addi 5 0 8192)),
     (88, .scalar 4 (.addi 5 5 1432)),
     (92, .scalar 4 (.store .double 5 11 0)),
     (96, .scalar 2 (.add 10 0 9))]
  | .at98 =>
    [(98, match linked with | .runner => .hmac (.jal 1 38766) | .node => .hmac (.jal 1 39950))]
  | .at102 =>
    [(102, .scalar 4 (.branch .ne 10 0 902))]
  | .at106 =>
    [(106, .scalar 4 (.addi 6 18 480)),
     (110, .scalar 4 (.load .double 7 6 8)),
     (114, .scalar 4 (.add 21 6 7)),
     (118, .scalar 4 (.load .double 22 6 16)),
     (122, .scalar 4 (.load .double 5 21 0)),
     (126, .scalar 2 (.addi 17 0 2)),
     (128, .scalar 4 (.branch .ne 5 17 876))]
  | .at132 =>
    [(132, .scalar 2 (.addi 17 0 1)),
     (134, .scalar 4 (.branch .geu 17 22 870))]
  | .at138 =>
    [(138, .scalar 4 (.addi 28 21 32)),
     (142, .scalar 4 (.load .double 5 28 0)),
     (146, .scalar 2 (.addi 17 0 1)),
     (148, .scalar 4 (.branch .ne 5 17 856))]
  | .at152 =>
    [(152, .scalar 4 (.load .double 5 28 16)),
     (156, .scalar 4 (.addi 17 0 64)),
     (160, .scalar 4 (.branch .ne 5 17 844))]
  | .at164 =>
    [(164, .scalar 2 (.store .double 28 2 120)),
     (166, .scalar 2 (.addi 17 0 2)),
     (168, .scalar 4 (.branch .geu 17 22 836))]
  | .at172 =>
    [(172, .scalar 4 (.addi 28 21 64)),
     (176, .scalar 4 (.load .double 5 28 0)),
     (180, .scalar 2 (.addi 17 0 1)),
     (182, .scalar 4 (.branch .ne 5 17 822))]
  | .at186 =>
    [(186, .scalar 4 (.load .double 6 28 8)),
     (190, .scalar 2 (.add 6 6 20)),
     (192, .scalar 4 (.load .double 7 28 16)),
     (196, .scalar 2 (.addi 5 0 8)),
     (198, .scalar 4 (.branch .ltu 5 7 806))]
  | .at202 =>
    [(202, .scalar 4 (.branch .eq 7 0 12))]
  | .at206 =>
    [(206, .scalar 4 (.load .byte 5 6 0)),
     (210, .scalar 4 (.branch .eq 5 0 794))]
  | .at214 =>
    [(214, .scalar 2 (.add 10 0 6)),
     (216, .scalar 2 (.add 11 0 7))]
  | .at218 =>
    [(218, .hmac (.jal 1 (-954)))]
  | .at222 =>
    [(222, .scalar 4 (.store .double 10 19 72)),
     (226, .scalar 2 (.addi 23 0 3)),
     (228, .scalar 2 (.addi 24 0 0)),
     (230, .scalar 2 (.addi 25 0 0)),
     (232, .scalar 2 (.addi 26 0 0))]
  | .at234 =>
    [(234, .scalar 4 (.branch .geu 23 22 602))]
  | .at238 =>
    [(238, .scalar 4 (.slli 28 23 5)),
     (242, .scalar 2 (.add 28 28 21)),
     (244, .scalar 4 (.load .double 5 28 0)),
     (248, .scalar 2 (.addi 17 0 1)),
     (250, .scalar 4 (.branch .ne 5 17 754))]
  | .at254 =>
    [(254, .scalar 4 (.load .double 30 28 8)),
     (258, .scalar 2 (.add 30 30 20)),
     (260, .scalar 4 (.load .double 31 28 16)),
     (264, .scalar 4 (.branch .eq 24 0 50))]
  | .at268 =>
    [(268, .scalar 2 (.load .double 15 2 112)),
     (270, .scalar 2 (.addi 5 0 0))]
  | .at272 =>
    [(272, .scalar 4 (.branch .ltu 5 15 10))]
  | .at276 =>
    [(276, .scalar 4 (.branch .ltu 15 31 38))]
  | .at280 =>
    [(280, .scalar 2 (.jump 724))]
  | .at282 =>
    [(282, .scalar 4 (.branch .geu 5 31 722))]
  | .at286 =>
    [(286, .scalar 4 (.add 6 24 5)),
     (290, .scalar 4 (.load .byte 6 6 0)),
     (294, .scalar 4 (.add 7 30 5)),
     (298, .scalar 4 (.load .byte 7 7 0)),
     (302, .scalar 4 (.branch .ltu 6 7 12))]
  | .at306 =>
    [(306, .scalar 4 (.branch .ltu 7 6 698))]
  | .at310 =>
    [(310, .scalar 2 (.addi 5 5 1)),
     (312, .scalar 2 (.jump (-40)))]
  | .at314 =>
    [(314, .scalar 2 (.add 24 0 30)),
     (316, .scalar 2 (.store .double 31 2 112)),
     (318, .scalar 4 (.addi 17 0 128)),
     (322, .scalar 4 (.branch .geu 25 17 682))]
  | .at326 =>
    [(326, .scalar 4 (.addi 29 23 1)),
     (330, .scalar 4 (.branch .geu 29 22 674))]
  | .at334 =>
    [(334, .scalar 4 (.slli 28 29 5)),
     (338, .scalar 2 (.add 28 28 21)),
     (340, .scalar 2 (.addi 5 0 24)),
     (342, .common (.core (.mul false 5 25 5))),
     (346, .scalar 4 (.addi 16 19 136)),
     (350, .scalar 2 (.add 16 16 5)),
     (352, .hmac (.sub 5 30 20)),
     (356, .scalar 4 (.store .word 5 16 0)),
     (360, .scalar 4 (.store .word 31 16 4)),
     (364, .scalar 4 (.load .double 5 28 0)),
     (368, .scalar 4 (.store .word 5 16 16)),
     (372, .scalar 4 (.load .double 6 28 8)),
     (376, .scalar 4 (.load .double 7 28 16)),
     (380, .scalar 2 (.addi 17 0 1)),
     (382, .scalar 4 (.branch .eq 5 17 38))]
  | .at386 =>
    [(386, .scalar 2 (.addi 5 0 1)),
     (388, .scalar 4 (.addi 17 0 55)),
     (392, .scalar 4 (.branch .geu 17 7 12))]
  | .at396 =>
    [(396, .scalar 2 (.add 14 0 7))]
  | .at398 =>
    [(398, .scalar 2 (.addi 5 5 1)),
     (400, .scalar 2 (.srli 14 14 8)),
     (402, .scalar 2 (.branch .ne 14 0 (-4)))]
  | .at404 =>
    [(404, .hmac (.sub 6 6 5)),
     (408, .scalar 2 (.add 7 7 5)),
     (410, .scalar 4 (.store .word 6 16 8)),
     (414, .scalar 4 (.store .word 7 16 12)),
     (418, .scalar 2 (.jump 396))]
  | .at420 =>
    [(420, .scalar 4 (.store .word 6 16 8)),
     (424, .scalar 4 (.store .word 7 16 12)),
     (428, .scalar 2 (.add 6 6 20)),
     (430, .scalar 4 (.auipc 15 0)),
     (434, .scalar 4 (.addi 15 15 610)),
     (438, .scalar 2 (.addi 17 0 2)),
     (440, .scalar 4 (.branch .ne 31 17 98))]
  | .at444 =>
    [(444, .scalar 4 (.load .byte 5 30 0)),
     (448, .scalar 4 (.load .byte 14 30 1)),
     (452, .scalar 2 (.slli 14 14 8)),
     (454, .scalar 4 (.or 5 5 14)),
     (458, .half 14 15 0),
     (462, .scalar 4 (.branch .ne 5 14 36))]
  | .at466 =>
    [(466, .scalar 2 (.addi 17 0 2)),
     (468, .scalar 4 (.branch .ne 7 17 536))]
  | .at472 =>
    [(472, .scalar 4 (.load .byte 13 6 0)),
     (476, .scalar 4 (.load .byte 14 6 1)),
     (480, .scalar 2 (.slli 14 14 8)),
     (482, .scalar 2 (.or 13 13 14)),
     (484, .half 14 15 2),
     (488, .scalar 4 (.branch .ne 13 14 516))]
  | .at492 =>
    [(492, .ori 26 26 1),
     (496, .scalar 2 (.jump 318))]
  | .at498 =>
    [(498, .half 14 15 4),
     (502, .scalar 4 (.branch .ne 5 14 312))]
  | .at506 =>
    [(506, .scalar 2 (.addi 17 0 4)),
     (508, .scalar 4 (.branch .ne 7 17 306))]
  | .at512 =>
    [(512, .scalar 4 (.addi 10 19 80)),
     (516, .scalar 2 (.add 11 0 6)),
     (518, .scalar 2 (.addi 12 0 4))]
  | .at520 =>
    [(520, .hmac (.jal 1 (-1416)))]
  | .at524 =>
    [(524, .scalar 4 (.load .double 13 19 120)),
     (528, .ori 13 13 1),
     (532, .scalar 4 (.store .double 13 19 120)),
     (536, .scalar 2 (.jump 278))]
  | .at538 =>
    [(538, .scalar 2 (.addi 17 0 3)),
     (540, .scalar 4 (.branch .ne 31 17 120))]
  | .at544 =>
    [(544, .scalar 4 (.load .byte 5 30 0)),
     (548, .scalar 4 (.load .byte 14 30 1)),
     (552, .scalar 2 (.slli 14 14 8)),
     (554, .scalar 4 (.or 5 5 14)),
     (558, .scalar 4 (.load .byte 14 30 2)),
     (562, .scalar 2 (.slli 14 14 16)),
     (564, .scalar 4 (.or 5 5 14)),
     (568, .common (.loadUnsignedWord 14 15 8)),
     (572, .scalar 4 (.branch .ne 5 14 48))]
  | .at576 =>
    [(576, .scalar 2 (.addi 5 0 2)),
     (578, .scalar 4 (.branch .ltu 5 7 236))]
  | .at582 =>
    [(582, .scalar 4 (.branch .eq 7 0 12))]
  | .at586 =>
    [(586, .scalar 4 (.load .byte 5 6 0)),
     (590, .scalar 4 (.branch .eq 5 0 224))]
  | .at594 =>
    [(594, .scalar 2 (.add 10 0 6)),
     (596, .scalar 2 (.add 11 0 7))]
  | .at598 =>
    [(598, .hmac (.jal 1 (-1334)))]
  | .at602 =>
    [(602, .scalar 4 (.store .double 10 19 88)),
     (606, .scalar 4 (.load .double 13 19 120)),
     (610, .ori 13 13 2),
     (614, .scalar 4 (.store .double 13 19 120)),
     (618, .scalar 2 (.jump 196))]
  | .at620 =>
    [(620, .common (.loadUnsignedWord 14 15 12)),
     (624, .scalar 4 (.branch .ne 5 14 190))]
  | .at628 =>
    [(628, .scalar 2 (.addi 17 0 16)),
     (630, .scalar 4 (.branch .ne 7 17 184))]
  | .at634 =>
    [(634, .scalar 4 (.addi 10 19 96)),
     (638, .scalar 2 (.add 11 0 6)),
     (640, .scalar 2 (.addi 12 0 16))]
  | .at642 =>
    [(642, .hmac (.jal 1 (-1538)))]
  | .at646 =>
    [(646, .scalar 4 (.load .double 13 19 120)),
     (650, .ori 13 13 4),
     (654, .scalar 4 (.store .double 13 19 120)),
     (658, .scalar 2 (.jump 156))]
  | .at660 =>
    [(660, .scalar 2 (.addi 17 0 4)),
     (662, .scalar 4 (.branch .ne 31 17 90))]
  | .at666 =>
    [(666, .scalar 4 (.load .byte 5 30 0)),
     (670, .scalar 4 (.load .byte 14 30 1)),
     (674, .scalar 2 (.slli 14 14 8)),
     (676, .scalar 4 (.or 5 5 14)),
     (680, .scalar 4 (.load .byte 14 30 2)),
     (684, .scalar 2 (.slli 14 14 16)),
     (686, .scalar 4 (.or 5 5 14)),
     (690, .scalar 4 (.load .byte 14 30 3)),
     (694, .scalar 2 (.slli 14 14 24)),
     (696, .scalar 4 (.or 5 5 14)),
     (700, .common (.loadUnsignedWord 14 15 16)),
     (704, .scalar 4 (.branch .ne 5 14 110))]
  | .at708 =>
    [(708, .scalar 2 (.addi 5 0 2)),
     (710, .scalar 4 (.branch .ltu 5 7 104))]
  | .at714 =>
    [(714, .scalar 4 (.branch .eq 7 0 12))]
  | .at718 =>
    [(718, .scalar 4 (.load .byte 5 6 0)),
     (722, .scalar 4 (.branch .eq 5 0 92))]
  | .at726 =>
    [(726, .scalar 2 (.add 10 0 6)),
     (728, .scalar 2 (.add 11 0 7))]
  | .at730 =>
    [(730, .hmac (.jal 1 (-1466)))]
  | .at734 =>
    [(734, .scalar 4 (.store .double 10 19 112)),
     (738, .scalar 4 (.load .double 13 19 120)),
     (742, .ori 13 13 8),
     (746, .scalar 4 (.store .double 13 19 120)),
     (750, .scalar 2 (.jump 64))]
  | .at752 =>
    [(752, .scalar 2 (.addi 17 0 9)),
     (754, .scalar 4 (.branch .ne 31 17 60))]
  | .at758 =>
    [(758, .scalar 2 (.addi 5 0 0))]
  | .at760 =>
    [(760, .scalar 4 (.add 13 30 5)),
     (764, .scalar 4 (.load .byte 13 13 0)),
     (768, .scalar 4 (.add 14 15 5)),
     (772, .scalar 4 (.load .byte 14 14 24)),
     (776, .scalar 4 (.branch .ne 13 14 38))]
  | .at780 =>
    [(780, .scalar 2 (.addi 5 5 1)),
     (782, .scalar 2 (.addi 17 0 9)),
     (784, .scalar 4 (.branch .ltu 5 17 (-24)))]
  | .at788 =>
    [(788, .scalar 4 (.addi 17 0 33)),
     (792, .scalar 4 (.branch .ne 7 17 212))]
  | .at796 =>
    [(796, .scalar 4 (.addi 10 19 32)),
     (800, .scalar 2 (.add 11 0 6)),
     (802, .scalar 4 (.addi 12 0 33))]
  | .at806 =>
    [(806, .hmac (.jal 1 (-1702)))]
  | .at810 =>
    [(810, .ori 26 26 2)]
  | .at814 =>
    [(814, .scalar 2 (.addi 25 25 1)),
     (816, .scalar 4 (.addi 29 23 1)),
     (820, .scalar 4 (.slli 28 29 5)),
     (824, .scalar 2 (.add 28 28 21)),
     (826, .scalar 4 (.load .double 5 28 24)),
     (830, .scalar 4 (.add 23 29 5)),
     (834, .scalar 2 (.jump (-600)))]
  | .at836 =>
    [(836, .scalar 2 (.addi 17 0 3)),
     (838, .scalar 4 (.branch .ne 26 17 166))]
  | .at842 =>
    [(842, .scalar 4 (.store .double 25 19 128)),
     (846, .scalar 4 (.addi 10 19 32)),
     (850, .scalar 4 (.addi 11 18 376))]
  | .at854 =>
    [(854, match linked with | .runner => .hmac (.jal 1 26842) | .node => .hmac (.jal 1 28026))]
  | .at858 =>
    [(858, .scalar 2 (.branch .ne 10 0 146))]
  | .at860 =>
    [(860, .scalar 4 (.addi 10 18 376)),
     (864, .scalar 4 (.addi 11 0 64)),
     (868, .scalar 2 (.add 12 0 19)),
     (870, .scalar 2 (.addi 13 0 1))]
  | .at872 =>
    [(872, .hmac (.jal 1 (-1272)))]
  | .at876 =>
    [(876, .scalar 2 (.load .double 28 2 120)),
     (878, .scalar 4 (.load .double 5 28 8)),
     (882, .scalar 4 (.add 11 20 5)),
     (886, .scalar 4 (.addi 10 18 8)),
     (890, .scalar 4 (.addi 12 0 64))]
  | .at894 =>
    [(894, .hmac (.jal 1 (-1790)))]
  | .at898 =>
    [(898, .scalar 2 (.load .double 28 2 120)),
     (900, .scalar 4 (.load .double 23 28 8)),
     (904, .scalar 4 (.addi 23 23 64)),
     (908, .scalar 4 (.load .double 5 21 8)),
     (912, .scalar 4 (.load .double 6 21 16)),
     (916, .scalar 4 (.add 24 5 6)),
     (920, .hmac (.sub 24 24 23)),
     (924, .scalar 4 (.addi 10 18 72)),
     (928, .scalar 2 (.add 11 0 24)),
     (930, .scalar 4 (.addi 12 0 192))]
  | .at934 =>
    [(934, .hmac (.jal 1 (-1606)))]
  | .at938 =>
    [(938, .scalar 4 (.add 11 20 23)),
     (942, .scalar 2 (.add 12 0 24))]
  | .at944 =>
    [(944, .hmac (.jal 1 (-1840)))]
  | .at948 =>
    [(948, .scalar 4 (.addi 11 18 72)),
     (952, .hmac (.sub 11 10 11)),
     (956, .scalar 4 (.addi 10 18 72)),
     (960, .scalar 4 (.addi 12 18 440)),
     (964, .scalar 2 (.addi 13 0 1))]
  | .at966 =>
    [(966, .hmac (.jal 1 (-1366)))]
  | .at970 =>
    [(970, .scalar 4 (.addi 10 19 32)),
     (974, .scalar 4 (.addi 11 18 440)),
     (978, .scalar 4 (.addi 12 18 8)),
     (982, .scalar 4 (.addi 13 18 472))]
  | .at986 =>
    [(986, match linked with | .runner => .hmac (.jal 1 31334) | .node => .hmac (.jal 1 32518))]
  | .at990 =>
    [(990, .scalar 2 (.branch .ne 10 0 14))]
  | .at992 =>
    [(992, .scalar 4 (.load .double 5 18 472)),
     (996, .scalar 4 (.branch .eq 5 0 8))]
  | .at1000 =>
    [(1000, .scalar 2 (.addi 10 0 0)),
     (1002, .scalar 2 (.jump 4))]
  | .at1004 =>
    [(1004, .scalar 2 (.addi 10 0 4))]
  | .at1006 =>
    [(1006, .scalar 2 (.load .double 1 2 0)),
     (1008, .scalar 2 (.load .double 8 2 8)),
     (1010, .scalar 2 (.load .double 9 2 16)),
     (1012, .scalar 2 (.load .double 18 2 24)),
     (1014, .scalar 2 (.load .double 19 2 32)),
     (1016, .scalar 2 (.load .double 20 2 40)),
     (1018, .scalar 2 (.load .double 21 2 48)),
     (1020, .scalar 2 (.load .double 22 2 56)),
     (1022, .scalar 2 (.load .double 23 2 64)),
     (1024, .scalar 2 (.load .double 24 2 72)),
     (1026, .scalar 2 (.load .double 25 2 80)),
     (1028, .scalar 2 (.load .double 26 2 88)),
     (1030, .scalar 2 (.load .double 27 2 96))]
  | .at1032 =>
    [(1032, .scalar 2 (.addi 2 2 128))]
  | .at1034 =>
    [(1034, .scalar 2 .ret)]

def blocks : List Block :=
  [.at0, .at2, .at28, .at36, .at48, .at56, .at60, .at68, .at76, .at98,
   .at102, .at106, .at132, .at138, .at152, .at164, .at172, .at186, .at202, .at206,
   .at214, .at218, .at222, .at234, .at238, .at254, .at268, .at272, .at276, .at280,
   .at282, .at286, .at306, .at310, .at314, .at326, .at334, .at386, .at396, .at398,
   .at404, .at420, .at444, .at466, .at472, .at492, .at498, .at506, .at512, .at520,
   .at524, .at538, .at544, .at576, .at582, .at586, .at594, .at598, .at602, .at620,
   .at628, .at634, .at642, .at646, .at660, .at666, .at708, .at714, .at718, .at726,
   .at730, .at734, .at752, .at758, .at760, .at780, .at788, .at796, .at806, .at810,
   .at814, .at836, .at842, .at854, .at858, .at860, .at872, .at876, .at894, .at898,
   .at934, .at938, .at944, .at948, .at966, .at970, .at986, .at990, .at992, .at1000,
   .at1004, .at1006, .at1032, .at1034]

set_option maxHeartbeats 24000000 in
theorem program_blocks (linked : LinkedImage) :
    program linked = blocks.flatMap (Block.code linked) := by
  cases linked <;> decide +kernel

theorem Block.in_program (b : Block) (linked : LinkedImage) {row : Row}
    (mem : row ∈ b.code linked) : row ∈ program linked := by
  have present : b ∈ blocks := by cases b <;> decide +kernel
  rw [program_blocks]
  exact List.mem_flatMap.mpr ⟨b, present, mem⟩

end Discv5.ENRDecode.RISCV64
