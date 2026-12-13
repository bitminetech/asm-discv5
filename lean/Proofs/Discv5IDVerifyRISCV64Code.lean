import Models.Discv5IDVerifyNativeImage
import ImportedProofs.Discv5HashRISCV64.Image

namespace Discv5.IDVerify.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.MsgFinish.RISCV64 (moveSite scalarSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def verifyEdge : LinkLayout → Site
  | .linuxNode => scalarSite 0x70 0x520070ef (.JAL (0x7520, r 1))
  | .linuxRunner => scalarSite 0x70 0x080070ef (.JAL (0x7080, r 1))

def sites (layout : LinkLayout) : List Site :=
  [⟨0x00, .compressed 0x7169, .C_ADDI16SP (-19), .ITYPE (-304, r 2, r 2, .ADDI)⟩,
   storeSite 0x02 0xe006 0 (r 1), storeSite 0x04 0xe422 1 (r 8),
   storeSite 0x06 0xe826 2 (r 9), storeSite 0x08 0xec4a 3 (r 18),
   storeSite 0x0a 0xf04e 4 (r 19), storeSite 0x0c 0xf452 5 (r 20),
   storeSite 0x0e 0xf856 6 (r 21), storeSite 0x10 0xfc5a 7 (r 22),
   storeSite 0x12 0xe0de 8 (r 23), storeSite 0x14 0xe4e2 9 (r 24),
   storeSite 0x16 0xe8e6 10 (r 25), storeSite 0x18 0xecea 11 (r 26),
   storeSite 0x1a 0xf0ee 12 (r 27), moveSite 0x1c 0x84aa (r 9) (r 10),
   moveSite 0x1e 0x89ae (r 19) (r 11), moveSite 0x20 0x8932 (r 18) (r 12),
   scalarSite 0x22 0x0a060a13 (.ITYPE (160, r 12, r 20, .ADDI)),
   moveSite 0x26 0x8ab6 (r 21) (r 13), moveSite 0x28 0x8b3a (r 22) (r 14),
   ⟨0x2a, .compressed 0x1888, .C_ADDI4SPN (c 2, 28), .ITYPE (112, r 2, r 10, .ADDI)⟩,
   scalarSite 0x2c 0x00000597 (.UTYPE (0, r 11, .AUIPC)),
   scalarSite 0x30 0xdd458593 (.ITYPE (-556, r 11, r 11, .ADDI)),
   ⟨0x34, .compressed 0x466d, .C_LI (27, r 12), .ITYPE (27, r 0, r 12, .ADDI)⟩,
   scalarSite 0x36 0xefbfe0ef (.JAL (-0x1106, r 1)),
   moveSite 0x3a 0x85ce (r 11) (r 19),
   scalarSite 0x3c 0x03f00613 (.ITYPE (63, r 0, r 12, .ADDI)),
   scalarSite 0x40 0xef1fe0ef (.JAL (-0x1110, r 1)),
   moveSite 0x44 0x85d2 (r 11) (r 20),
   scalarSite 0x46 0x02100613 (.ITYPE (33, r 0, r 12, .ADDI)),
   scalarSite 0x4a 0xee7fe0ef (.JAL (-0x111a, r 1)),
   moveSite 0x4e 0x85d6 (r 11) (r 21),
   scalarSite 0x50 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalarSite 0x54 0xeddfe0ef (.JAL (-0x1124, r 1)),
   ⟨0x58, .compressed 0x1888, .C_ADDI4SPN (c 2, 28), .ITYPE (112, r 2, r 10, .ADDI)⟩,
   scalarSite 0x5a 0x09b00593 (.ITYPE (155, r 0, r 11, .ADDI)),
   ⟨0x5e, .compressed 0x0a10, .C_ADDI4SPN (c 4, 68), .ITYPE (272, r 2, r 12, .ADDI)⟩,
   ⟨0x60, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   scalarSite 0x62 0x8beff0ef (.JAL (-0xf42, r 1)),
   moveSite 0x66 0x8526 (r 10) (r 9),
   ⟨0x68, .compressed 0x0a0c, .C_ADDI4SPN (c 3, 68), .ITYPE (272, r 2, r 11, .ADDI)⟩,
   scalarSite 0x6a 0x06090613 (.ITYPE (96, r 18, r 12, .ADDI)),
   moveSite 0x6e 0x86da (r 13) (r 22), verifyEdge layout,
   ⟨0x74, .compressed 0xc111, .C_BEQZ (2, c 2), .BTYPE (4, r 0, r 10, .BEQ)⟩,
   ⟨0x76, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   loadSite 0x78 0x6082 0 (r 1), loadSite 0x7a 0x6422 1 (r 8),
   loadSite 0x7c 0x64c2 2 (r 9), loadSite 0x7e 0x6962 3 (r 18),
   loadSite 0x80 0x7982 4 (r 19), loadSite 0x82 0x7a22 5 (r 20),
   loadSite 0x84 0x7ac2 6 (r 21), loadSite 0x86 0x7b62 7 (r 22),
   loadSite 0x88 0x6b86 8 (r 23), loadSite 0x8a 0x6c26 9 (r 24),
   loadSite 0x8c 0x6cc6 10 (r 25), loadSite 0x8e 0x6d66 11 (r 26),
   loadSite 0x90 0x7d86 12 (r 27),
   ⟨0x92, .compressed 0x6155, .C_ADDI16SP 19, .ITYPE (304, r 2, r 2, .ADDI)⟩,
   ⟨0x94, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image (layout : LinkLayout) : List (BitVec 8) := (bytes layout).map UInt8.toBitVec

theorem image_bytes (layout : LinkLayout) :
    (sites layout).flatMap (·.encoding.bytes) ++ [0x13, 0] = image layout := by
  cases layout <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 45000000 in
theorem encoding_at {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    encodingAt (image layout) site.offset = some site.encoding := by
  cases layout <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 45000000 in
set_option linter.unusedSimpArgs false in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {layout : LinkLayout} {site : Site} (inside : site ∈ sites layout) :
    site.encoding.decode.run m = .ok site.instr m := by
  cases layout <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, moveSite, scalarSite, verifyEdge, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

end Discv5.IDVerify.RISCV64
