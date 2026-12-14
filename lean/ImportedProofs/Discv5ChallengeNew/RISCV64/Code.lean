import ImportedProofs.Discv5RandomRISCV64.Image

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.MsgFinish.RISCV64 (scalarSite moveSite)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

abbrev Word := BitVec 64

/-- Unrelaxed archive extent, including eight call relocation pairs. -/
def archive : List UInt8 := [
  0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0, 0x52, 0xf4,
  0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8, 0xea, 0xec, 0xee, 0xf0,
  0x2a, 0x8d, 0xae, 0x84, 0x83, 0x39, 0x8d, 0x00, 0x13, 0x0a, 0x8d, 0x08, 0x26, 0x85,
  0x93, 0x05, 0x8a, 0x02, 0x13, 0x06, 0x00, 0x02, 0x97, 0x00, 0x00, 0x00, 0xe7, 0x80,
  0x00, 0x00, 0x13, 0x85, 0x04, 0x02, 0x93, 0x05, 0x0d, 0x02, 0x13, 0x06, 0x00, 0x02,
  0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0x00, 0x00, 0x83, 0x32, 0x8d, 0x01, 0x85, 0x02,
  0x23, 0xb0, 0x54, 0x04, 0x4e, 0x85, 0x93, 0x85, 0x84, 0x04, 0x41, 0x46, 0x97, 0x00,
  0x00, 0x00, 0xe7, 0x80, 0x00, 0x00, 0x13, 0x85, 0x84, 0x05, 0x97, 0x05, 0x00, 0x00,
  0x93, 0x85, 0x05, 0x00, 0x19, 0x46, 0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0x00, 0x00,
  0x23, 0x00, 0x05, 0x00, 0x85, 0x42, 0xa3, 0x00, 0x55, 0x00, 0x85, 0x42, 0x23, 0x01,
  0x55, 0x00, 0x0d, 0x05, 0x93, 0x05, 0x0a, 0x01, 0x31, 0x46, 0x97, 0x00, 0x00, 0x00,
  0xe7, 0x80, 0x00, 0x00, 0x23, 0x00, 0x05, 0x00, 0xe1, 0x42, 0xa3, 0x00, 0x55, 0x00,
  0x13, 0x09, 0x25, 0x00, 0x4e, 0x85, 0xca, 0x85, 0x41, 0x46, 0x97, 0x00, 0x00, 0x00,
  0xe7, 0x80, 0x00, 0x00, 0x6a, 0x85, 0x93, 0x05, 0x8a, 0x02, 0x97, 0x00, 0x00, 0x00,
  0xe7, 0x80, 0x00, 0x00, 0x01, 0xc1, 0x28, 0x79, 0xaa, 0x85, 0x13, 0x05, 0x09, 0x01,
  0x21, 0x46, 0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0x00, 0x00, 0x82, 0x60, 0x22, 0x64,
  0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b,
  0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80
]

/-- Linux runner and node have identical relaxed instructions in this entry. -/
def image : List (BitVec 8) := [
  0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0, 0x52, 0xf4,
  0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8, 0xea, 0xec, 0xee, 0xf0,
  0x2a, 0x8d, 0xae, 0x84, 0x83, 0x39, 0x8d, 0x00, 0x13, 0x0a, 0x8d, 0x08, 0x26, 0x85,
  0x93, 0x05, 0x8a, 0x02, 0x13, 0x06, 0x00, 0x02, 0xef, 0xd0, 0xff, 0xe1, 0x13, 0x85,
  0x04, 0x02, 0x93, 0x05, 0x0d, 0x02, 0x13, 0x06, 0x00, 0x02, 0xef, 0xd0, 0xff, 0xe0,
  0x83, 0x32, 0x8d, 0x01, 0x85, 0x02, 0x23, 0xb0, 0x54, 0x04, 0x4e, 0x85, 0x93, 0x85,
  0x84, 0x04, 0x41, 0x46, 0xef, 0xe0, 0x8f, 0x85, 0x13, 0x85, 0x84, 0x05, 0x97, 0xf5,
  0xff, 0xff, 0x93, 0x85, 0x85, 0xc9, 0x19, 0x46, 0xef, 0xd0, 0x7f, 0xde, 0x23, 0x00,
  0x05, 0x00, 0x85, 0x42, 0xa3, 0x00, 0x55, 0x00, 0x85, 0x42, 0x23, 0x01, 0x55, 0x00,
  0x0d, 0x05, 0x93, 0x05, 0x0a, 0x01, 0x31, 0x46, 0xef, 0xd0, 0xbf, 0xdc, 0x23, 0x00,
  0x05, 0x00, 0xe1, 0x42, 0xa3, 0x00, 0x55, 0x00, 0x13, 0x09, 0x25, 0x00, 0x4e, 0x85,
  0xca, 0x85, 0x41, 0x46, 0xef, 0xe0, 0x2f, 0x81, 0x6a, 0x85, 0x93, 0x05, 0x8a, 0x02,
  0xef, 0xf0, 0x9f, 0x88, 0x11, 0xc1, 0x28, 0x79, 0xaa, 0x85, 0x13, 0x05, 0x09, 0x01,
  0x21, 0x46, 0xef, 0xd0, 0x9f, 0xe5, 0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69,
  0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c,
  0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80
]

def copyBase (base : Word) : Word := base - 0x21b0#64
def randomBase (base : Word) : Word := base - 0x1f50#64
def nodeFindBase (base : Word) : Word := base - 0x6d0#64
def storeBase (base : Word) : Word := base - 0x20f0#64
def protocolAddress (base : Word) : Word := base - 0x1308#64

theorem archive_length : archive.length = 250 := by decide +kernel

theorem image_length : image.length = 218 := by decide +kernel

def edges : List Site :=
  [scalarSite 50 0xe1ffd0ef (.JAL (-8674, .Regidx 1)),
   scalarSite 66 0xe0ffd0ef (.JAL (-8690, .Regidx 1)),
   scalarSite 88 0x858fe0ef (.JAL (-8104, .Regidx 1)),
   scalarSite 106 0xde7fd0ef (.JAL (-8730, .Regidx 1)),
   scalarSite 134 0xdcbfd0ef (.JAL (-8758, .Regidx 1)),
   scalarSite 158 0x812fe0ef (.JAL (-8174, .Regidx 1)),
   scalarSite 168 0x889ff0ef (.JAL (-1912, .Regidx 1)),
   scalarSite 184 0xe59fd0ef (.JAL (-8616, .Regidx 1))]


private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, (r 2), (r 2), .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1),
   storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18),
   storeSite 10 0xf04e 4 (r 19),
   storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21),
   storeSite 16 0xfc5a 7 (r 22),
   storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24),
   storeSite 22 0xe8e6 10 (r 25),
   storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   moveSite 28 0x8d2a (r 26) (r 10),
   moveSite 30 0x84ae (r 9) (r 11),
   scalarSite 32 0x008d3983 (.LOAD (8, (r 26), (r 19), false, 8)),
   scalarSite 36 0x088d0a13 (.ITYPE (136, (r 26), (r 20), .ADDI)),
   moveSite 40 0x8526 (r 10) (r 9),
   scalarSite 42 0x028a0593 (.ITYPE (40, (r 20), (r 11), .ADDI)),
   scalarSite 46 0x02000613 (.ITYPE (32, r 0, (r 12), .ADDI)),
   scalarSite 50 0xe1ffd0ef (.JAL (-8674, .Regidx 1)),
   scalarSite 54 0x02048513 (.ITYPE (32, (r 9), (r 10), .ADDI)),
   scalarSite 58 0x020d0593 (.ITYPE (32, (r 26), (r 11), .ADDI)),
   scalarSite 62 0x02000613 (.ITYPE (32, r 0, (r 12), .ADDI)),
   scalarSite 66 0xe0ffd0ef (.JAL (-8690, .Regidx 1)),
   scalarSite 70 0x018d3283 (.LOAD (24, (r 26), (r 5), false, 8)),
   ⟨74, .compressed 0x0285, .C_ADDI (1, (r 5)), .ITYPE (1, (r 5), (r 5), .ADDI)⟩,
   scalarSite 76 0x0454b023 (.STORE (64, (r 5), (r 9), 8)),
   moveSite 80 0x854e (r 10) (r 19),
   scalarSite 82 0x04848593 (.ITYPE (72, (r 9), (r 11), .ADDI)),
   ⟨86, .compressed 0x4641, .C_LI (16, (r 12)), .ITYPE (16, r 0, (r 12), .ADDI)⟩,
   scalarSite 88 0x858fe0ef (.JAL (-8104, .Regidx 1)),
   scalarSite 92 0x05848513 (.ITYPE (88, (r 9), (r 10), .ADDI)),
   scalarSite 96 0xfffff597 (.UTYPE (-1, (r 11), .AUIPC)),
   scalarSite 100 0xc9858593 (.ITYPE (-872, (r 11), (r 11), .ADDI)),
   ⟨104, .compressed 0x4619, .C_LI (6, (r 12)), .ITYPE (6, r 0, (r 12), .ADDI)⟩,
   scalarSite 106 0xde7fd0ef (.JAL (-8730, .Regidx 1)),
   scalarSite 110 0x00050023 (.STORE (0, (r 0), (r 10), 1)),
   ⟨114, .compressed 0x4285, .C_LI (1, (r 5)), .ITYPE (1, r 0, (r 5), .ADDI)⟩,
   scalarSite 116 0x005500a3 (.STORE (1, (r 5), (r 10), 1)),
   ⟨120, .compressed 0x4285, .C_LI (1, (r 5)), .ITYPE (1, r 0, (r 5), .ADDI)⟩,
   scalarSite 122 0x00550123 (.STORE (2, (r 5), (r 10), 1)),
   ⟨126, .compressed 0x050d, .C_ADDI (3, (r 10)), .ITYPE (3, (r 10), (r 10), .ADDI)⟩,
   scalarSite 128 0x010a0593 (.ITYPE (16, (r 20), (r 11), .ADDI)),
   ⟨132, .compressed 0x4631, .C_LI (12, (r 12)), .ITYPE (12, r 0, (r 12), .ADDI)⟩,
   scalarSite 134 0xdcbfd0ef (.JAL (-8758, .Regidx 1)),
   scalarSite 138 0x00050023 (.STORE (0, (r 0), (r 10), 1)),
   ⟨142, .compressed 0x42e1, .C_LI (24, (r 5)), .ITYPE (24, r 0, (r 5), .ADDI)⟩,
   scalarSite 144 0x005500a3 (.STORE (1, (r 5), (r 10), 1)),
   scalarSite 148 0x00250913 (.ITYPE (2, (r 10), (r 18), .ADDI)),
   moveSite 152 0x854e (r 10) (r 19),
   moveSite 154 0x85ca (r 11) (r 18),
   ⟨156, .compressed 0x4641, .C_LI (16, (r 12)), .ITYPE (16, r 0, (r 12), .ADDI)⟩,
   scalarSite 158 0x812fe0ef (.JAL (-8174, .Regidx 1)),
   moveSite 162 0x856a (r 10) (r 26),
   scalarSite 164 0x028a0593 (.ITYPE (40, (r 20), (r 11), .ADDI)),
   scalarSite 168 0x889ff0ef (.JAL (-1912, .Regidx 1)),
   ⟨172, .compressed 0xc111, .C_BEQZ (2, c 2), .BTYPE (4, r 0, r 10, .BEQ)⟩,
   ⟨174, .compressed 0x7928, .C_LD (14, (c 2), (c 2)), .LOAD (112, (r 10), (r 10), false, 8)⟩,
   moveSite 176 0x85aa (r 11) (r 10),
   scalarSite 178 0x01090513 (.ITYPE (16, (r 18), (r 10), .ADDI)),
   ⟨182, .compressed 0x4621, .C_LI (8, (r 12)), .ITYPE (8, r 0, (r 12), .ADDI)⟩,
   scalarSite 184 0xe59fd0ef (.JAL (-8616, .Regidx 1)),
   loadSite 188 0x6082 0 (r 1),
   loadSite 190 0x6422 1 (r 8),
   loadSite 192 0x64c2 2 (r 9),
   loadSite 194 0x6962 3 (r 18),
   loadSite 196 0x7982 4 (r 19),
   loadSite 198 0x7a22 5 (r 20),
   loadSite 200 0x7ac2 6 (r 21),
   loadSite 202 0x7b62 7 (r 22),
   loadSite 204 0x6b86 8 (r 23),
   loadSite 206 0x6c26 9 (r 24),
   loadSite 208 0x6cc6 10 (r 25),
   loadSite 210 0x6d66 11 (r 26),
   loadSite 212 0x7d86 12 (r 27),
   ⟨214, .compressed 0x6165, .C_ADDI16SP (7), .ITYPE (112, (r 2), (r 2), .ADDI)⟩,
   ⟨216, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

set_option maxRecDepth 32768 in
theorem image_bytes : sites.flatMap (·.encoding.bytes) = image := by decide +kernel

theorem edge_bytes {site : Site} (inside : site ∈ edges) :
    encodingAt image site.offset = some site.encoding := by
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide +kernel


private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
theorem decoded (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (inside : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [scalarSite, storeSite, loadSite, moveSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem relative_calls (base : Word) :
    base + 50#64 - 8674#64 = copyBase base ∧
    base + 66#64 - 8690#64 = copyBase base ∧
    base + 88#64 - 8104#64 = randomBase base ∧
    base + 106#64 - 8730#64 = copyBase base ∧
    base + 134#64 - 8758#64 = copyBase base ∧
    base + 158#64 - 8174#64 = randomBase base ∧
    base + 168#64 - 1912#64 = nodeFindBase base ∧
    base + 184#64 - 8616#64 = storeBase base ∧
    base + 96#64 - 4096#64 - 872#64 = protocolAddress base := by
  unfold copyBase randomBase nodeFindBase storeBase protocolAddress
  repeat' constructor <;> bv_omega

end Discv5.ChallengeNew.RISCV64
