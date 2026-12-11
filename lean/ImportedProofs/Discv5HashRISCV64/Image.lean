import Models.Discv5MsgFinishRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.MsgFinish.RISCV64 (moveSite scalarSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

inductive LinkedImage
  | runner
  | node
  deriving DecidableEq

def copyEdge : Site := scalarSite 50 0xddfff0ef (.JAL (-546, r 1))
def shaEdge : LinkedImage → Site
  | .runner => scalarSite 62 0x1a2040ef (.JAL (16802, r 1))
  | .node => scalarSite 62 0x642040ef (.JAL (17986, r 1))
def keccakEdge : LinkedImage → Site
  | .runner => scalarSite 68 0x6dc040ef (.JAL (18140, r 1))
  | .node => scalarSite 68 0x37d040ef (.JAL (19324, r 1))

def sites (linked : LinkedImage) : List Site :=
  [⟨0, .compressed 0x7121, .C_ADDI16SP (-28), .ITYPE (-448, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   moveSite 28 0x84b2 (r 9) (r 12), moveSite 30 0x8936 (r 18) (r 13),
   scalarSite 32 0x14800293 (.ITYPE (328, r 0, r 5, .ADDI)),
   storeSite 36 0xf896 14 (r 5),
   ⟨38, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   storeSite 40 0xfc96 15 (r 5), storeSite 42 0xe12e 16 (r 11),
   moveSite 44 0x862e (r 12) (r 11), moveSite 46 0x85aa (r 11) (r 10),
   ⟨48, .compressed 0x0128, .C_ADDI4SPN (c 2, 34), .ITYPE (136, r 2, r 10, .ADDI)⟩,
   copyEdge,
   ⟨54, .compressed 0x1888, .C_ADDI4SPN (c 2, 28), .ITYPE (112, r 2, r 10, .ADDI)⟩,
   moveSite 56 0x85a6 (r 11) (r 9),
   scalarSite 58 0x00091563 (.BTYPE (10, r 0, r 18, .BNE)),
   shaEdge linked,
   ⟨66, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   keccakEdge linked,
   loadSite 72 0x6082 0 (r 1), loadSite 74 0x6422 1 (r 8), loadSite 76 0x64c2 2 (r 9),
   loadSite 78 0x6962 3 (r 18), loadSite 80 0x7982 4 (r 19), loadSite 82 0x7a22 5 (r 20),
   loadSite 84 0x7ac2 6 (r 21), loadSite 86 0x7b62 7 (r 22), loadSite 88 0x6b86 8 (r 23),
   loadSite 90 0x6c26 9 (r 24), loadSite 92 0x6cc6 10 (r 25), loadSite 94 0x6d66 11 (r 26),
   loadSite 96 0x7d86 12 (r 27),
   ⟨98, .compressed 0x6139, .C_ADDI16SP 28, .ITYPE (448, r 2, r 2, .ADDI)⟩,
   ⟨100, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : LinkedImage → List (BitVec 8)
  | .runner =>
    [0x21, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
     0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
     0xea, 0xec, 0xee, 0xf0, 0xb2, 0x84, 0x36, 0x89, 0x93, 0x02, 0x80, 0x14,
     0x96, 0xf8, 0xe1, 0x42, 0x96, 0xfc, 0x2e, 0xe1, 0x2e, 0x86, 0xaa, 0x85,
     0x28, 0x01, 0xef, 0xf0, 0xff, 0xdd, 0x88, 0x18, 0xa6, 0x85, 0x63, 0x15,
     0x09, 0x00, 0xef, 0x40, 0x20, 0x1a, 0x19, 0xa0, 0xef, 0x40, 0xc0, 0x6d,
     0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a,
     0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d,
     0x86, 0x7d, 0x39, 0x61, 0x82, 0x80]
  | .node =>
    [0x21, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
     0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
     0xea, 0xec, 0xee, 0xf0, 0xb2, 0x84, 0x36, 0x89, 0x93, 0x02, 0x80, 0x14,
     0x96, 0xf8, 0xe1, 0x42, 0x96, 0xfc, 0x2e, 0xe1, 0x2e, 0x86, 0xaa, 0x85,
     0x28, 0x01, 0xef, 0xf0, 0xff, 0xdd, 0x88, 0x18, 0xa6, 0x85, 0x63, 0x15,
     0x09, 0x00, 0xef, 0x40, 0x20, 0x64, 0x19, 0xa0, 0xef, 0x40, 0xd0, 0x37,
     0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a,
     0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d,
     0x86, 0x7d, 0x39, 0x61, 0x82, 0x80]

theorem byte_extents (linked : LinkedImage) : (image linked).length = 102 := by cases linked <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 15000000 in
theorem encoding_at {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    encodingAt (image linked) site.offset = some site.encoding := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (rdc, imm) => some (execute_C_ADDI4SPN rdc imm)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | i => Discv5.Bucket.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Discv5.Bucket.RISCV64.executeScalar scalar
  | _ => Discv5.Bucket.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

theorem image_bytes (linked : LinkedImage) : (sites linked).flatMap (·.encoding.bytes) = image linked := by
  cases linked <;> decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    site.encoding.decode.run m = .ok site.instr m := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, moveSite, scalarSite, copyEdge, shaEdge, keccakEdge, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem scalar_of_site {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    execute site.instr = Discv5.Bucket.RISCV64.executeScalar site.scalar := by
  cases linked <;> simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Discv5.Hash.RISCV64
