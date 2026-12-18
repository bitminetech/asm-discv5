import Models.Discv5DeriveKeysNativeImage
import ImportedProofs.Discv5HashRISCV64.Image

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.MsgFinish.RISCV64 (moveSite scalarSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def ecdhEdge : LinkLayout → Site
  | .linuxNode => scalarSite 0x48 0x7a8060ef (.JAL (26536, r 1))
  | .linuxRunner => scalarSite 0x48 0x308060ef (.JAL (25352, r 1))

def extractEdge : LinkLayout → Site
  | .linuxNode => scalarSite 0x9c 0x594040ef (.JAL (17812, r 1))
  | .linuxRunner => scalarSite 0x9c 0x0f4040ef (.JAL (16628, r 1))

def expandEdge : LinkLayout → Site
  | .linuxNode => scalarSite 0x104 0x53c040ef (.JAL (17724, r 1))
  | .linuxRunner => scalarSite 0x104 0x09c040ef (.JAL (16540, r 1))

def sites (layout : LinkLayout) : List Site :=
  [scalarSite 0x00 0xca010113 (.ITYPE (-864, r 2, r 2, .ADDI)),
   storeSite 0x04 0xe006 0 (r 1),
   storeSite 0x06 0xe422 1 (r 8),
   storeSite 0x08 0xe826 2 (r 9),
   storeSite 0x0a 0xec4a 3 (r 18),
   storeSite 0x0c 0xf04e 4 (r 19),
   storeSite 0x0e 0xf452 5 (r 20),
   storeSite 0x10 0xf856 6 (r 21),
   storeSite 0x12 0xfc5a 7 (r 22),
   storeSite 0x14 0xe0de 8 (r 23),
   storeSite 0x16 0xe4e2 9 (r 24),
   storeSite 0x18 0xe8e6 10 (r 25),
   storeSite 0x1a 0xecea 11 (r 26),
   storeSite 0x1c 0xf0ee 12 (r 27),
   moveSite 0x1e 0x84aa (r 9) (r 10),
   moveSite 0x20 0x892e (r 18) (r 11),
   moveSite 0x22 0x89b2 (r 19) (r 12),
   moveSite 0x24 0x8a36 (r 20) (r 13),
   moveSite 0x26 0x8aba (r 21) (r 14),
   scalarSite 0x28 0x07010313 (.ITYPE (112, r 2, r 6, .ADDI)),
   scalarSite 0x2c 0x02100293 (.ITYPE (33, r 0, r 5, .ADDI)),
   scalarSite 0x30 0x00533823 (.STORE (16, r 5, r 6, 8)),
   scalarSite 0x34 0x04000893 (.ITYPE (64, r 0, r 17, .ADDI)),
   scalarSite 0x38 0x01133023 (.STORE (0, r 17, r 6, 8)),
   ⟨0x3c, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 0x3e 0x01133423 (.STORE (8, r 17, r 6, 8)),
   moveSite 0x42 0x854a (r 10) (r 18),
   moveSite 0x44 0x85a6 (r 11) (r 9),
   ⟨0x46, .compressed 0x0130, .C_ADDI4SPN (c 4, 34), .ITYPE (136, r 2, r 12, .ADDI)⟩,
   ecdhEdge layout,
   ⟨0x4c, .compressed 0xe165, .C_BNEZ (112, c 2), .BTYPE (224, r 0, r 10, .BNE)⟩,
   scalarSite 0x4e 0x0b010313 (.ITYPE (176, r 2, r 6, .ADDI)),
   scalarSite 0x52 0x03f00293 (.ITYPE (63, r 0, r 5, .ADDI)),
   scalarSite 0x56 0x00533823 (.STORE (16, r 5, r 6, 8)),
   scalarSite 0x5a 0x05800893 (.ITYPE (88, r 0, r 17, .ADDI)),
   scalarSite 0x5e 0x01133023 (.STORE (0, r 17, r 6, 8)),
   ⟨0x62, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 0x64 0x01133423 (.STORE (8, r 17, r 6, 8)),
   ⟨0x68, .compressed 0x01a8, .C_ADDI4SPN (c 2, 50), .ITYPE (200, r 2, r 10, .ADDI)⟩,
   moveSite 0x6a 0x85ce (r 11) (r 19),
   scalarSite 0x6c 0x03f00613 (.ITYPE (63, r 0, r 12, .ADDI)),
   scalarSite 0x70 0x8a0ff0ef (.JAL (-3936, r 1)),
   scalarSite 0x74 0x08800293 (.ITYPE (136, r 0, r 5, .ADDI)),
   storeSite 0x78 0xe616 33 (r 5),
   scalarSite 0x7a 0x19010313 (.ITYPE (400, r 2, r 6, .ADDI)),
   scalarSite 0x7e 0x02000293 (.ITYPE (32, r 0, r 5, .ADDI)),
   scalarSite 0x82 0x00533823 (.STORE (16, r 5, r 6, 8)),
   scalarSite 0x86 0x03800893 (.ITYPE (56, r 0, r 17, .ADDI)),
   scalarSite 0x8a 0x01133023 (.STORE (0, r 17, r 6, 8)),
   ⟨0x8e, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 0x90 0x01133423 (.STORE (8, r 17, r 6, 8)),
   ⟨0x94, .compressed 0x1908, .C_ADDI4SPN (c 2, 44), .ITYPE (176, r 2, r 10, .ADDI)⟩,
   ⟨0x96, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨0x98, .compressed 0x0230, .C_ADDI4SPN (c 4, 66), .ITYPE (264, r 2, r 12, .ADDI)⟩,
   ⟨0x9a, .compressed 0x1334, .C_ADDI4SPN (c 5, 106), .ITYPE (424, r 2, r 13, .ADDI)⟩,
   extractEdge layout,
   scalarSite 0xa0 0x1c810313 (.ITYPE (456, r 2, r 6, .ADDI)),
   scalarSite 0xa4 0x05a00293 (.ITYPE (90, r 0, r 5, .ADDI)),
   scalarSite 0xa8 0x00533823 (.STORE (16, r 5, r 6, 8)),
   scalarSite 0xac 0x07800893 (.ITYPE (120, r 0, r 17, .ADDI)),
   scalarSite 0xb0 0x01133023 (.STORE (0, r 17, r 6, 8)),
   ⟨0xb4, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 0xb6 0x01133423 (.STORE (8, r 17, r 6, 8)),
   ⟨0xba, .compressed 0x1388, .C_ADDI4SPN (c 2, 120), .ITYPE (480, r 2, r 10, .ADDI)⟩,
   scalarSite 0xbc 0x00000597 (.UTYPE (0, r 11, .AUIPC)),
   scalarSite 0xc0 0xf0458593 (.ITYPE (-252, r 11, r 11, .ADDI)),
   ⟨0xc4, .compressed 0x4669, .C_LI (26, r 12), .ITYPE (26, r 0, r 12, .ADDI)⟩,
   scalarSite 0xc6 0x84aff0ef (.JAL (-4022, r 1)),
   moveSite 0xca 0x85d2 (r 11) (r 20),
   scalarSite 0xcc 0x04000613 (.ITYPE (64, r 0, r 12, .ADDI)),
   scalarSite 0xd0 0x840ff0ef (.JAL (-4032, r 1)),
   scalarSite 0xd4 0x02000293 (.ITYPE (32, r 0, r 5, .ADDI)),
   scalarSite 0xd8 0x24513023 (.STORE (576, r 5, r 2, 8)),
   scalarSite 0xdc 0x0e000293 (.ITYPE (224, r 0, r 5, .ADDI)),
   scalarSite 0xe0 0x24513423 (.STORE (584, r 5, r 2, 8)),
   scalarSite 0xe4 0x32810313 (.ITYPE (808, r 2, r 6, .ADDI)),
   scalarSite 0xe8 0x00033823 (.STORE (16, r 0, r 6, 8)),
   scalarSite 0xec 0x03800893 (.ITYPE (56, r 0, r 17, .ADDI)),
   scalarSite 0xf0 0x01133023 (.STORE (0, r 17, r 6, 8)),
   ⟨0xf4, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 0xf6 0x01133423 (.STORE (8, r 17, r 6, 8)),
   ⟨0xfa, .compressed 0x0b08, .C_ADDI4SPN (c 2, 100), .ITYPE (400, r 2, r 10, .ADDI)⟩,
   ⟨0xfc, .compressed 0x03ac, .C_ADDI4SPN (c 3, 114), .ITYPE (456, r 2, r 11, .ADDI)⟩,
   ⟨0xfe, .compressed 0x0490, .C_ADDI4SPN (c 4, 144), .ITYPE (576, r 2, r 12, .ADDI)⟩,
   ⟨0x100, .compressed 0x04b4, .C_ADDI4SPN (c 5, 146), .ITYPE (584, r 2, r 13, .ADDI)⟩,
   ⟨0x102, .compressed 0x1638, .C_ADDI4SPN (c 6, 202), .ITYPE (808, r 2, r 14, .ADDI)⟩,
   expandEdge layout,
   scalarSite 0x108 0x34013283 (.LOAD (832, r 2, r 5, false, 8)),
   scalarSite 0x10c 0x005ab023 (.STORE (0, r 5, r 21, 8)),
   scalarSite 0x110 0x34813283 (.LOAD (840, r 2, r 5, false, 8)),
   scalarSite 0x114 0x005ab423 (.STORE (8, r 5, r 21, 8)),
   scalarSite 0x118 0x35013283 (.LOAD (848, r 2, r 5, false, 8)),
   scalarSite 0x11c 0x005ab823 (.STORE (16, r 5, r 21, 8)),
   scalarSite 0x120 0x35813283 (.LOAD (856, r 2, r 5, false, 8)),
   scalarSite 0x124 0x005abc23 (.STORE (24, r 5, r 21, 8)),
   ⟨0x128, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨0x12a, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨0x12c, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   loadSite 0x12e 0x6082 0 (r 1),
   loadSite 0x130 0x6422 1 (r 8),
   loadSite 0x132 0x64c2 2 (r 9),
   loadSite 0x134 0x6962 3 (r 18),
   loadSite 0x136 0x7982 4 (r 19),
   loadSite 0x138 0x7a22 5 (r 20),
   loadSite 0x13a 0x7ac2 6 (r 21),
   loadSite 0x13c 0x7b62 7 (r 22),
   loadSite 0x13e 0x6b86 8 (r 23),
   loadSite 0x140 0x6c26 9 (r 24),
   loadSite 0x142 0x6cc6 10 (r 25),
   loadSite 0x144 0x6d66 11 (r 26),
   loadSite 0x146 0x7d86 12 (r 27),
   scalarSite 0x148 0x36010113 (.ITYPE (864, r 2, r 2, .ADDI)),
   ⟨0x14c, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image (layout : LinkLayout) : List (BitVec 8) := (bytes layout).map UInt8.toBitVec

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) = image layout := by
  cases layout <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 84000000 in
theorem encoding_at {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    encodingAt (image layout) site.offset = some site.encoding := by
  cases layout <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 84000000 in
set_option linter.unusedSimpArgs false in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  cases layout <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, moveSite, scalarSite, ecdhEdge, extractEdge, expandEdge, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

end Discv5.DeriveKeys.RISCV64
