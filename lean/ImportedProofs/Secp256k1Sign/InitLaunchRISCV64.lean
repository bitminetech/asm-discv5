import ImportedProofs.Secp256k1Sign.InitPreserveRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Crypto.ARM64.Imported (read8_write64_outside_ne)

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

def startCPU (s : CPU) := openedState s

def Outside (s : CPU) (a : Addr) := ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i

theorem preserved (s : CPU) (a : Addr) (off : Outside s a) :
    (openedState s).mem.read8 a = s.mem.read8 a := by
  have keep (rs : List (Reg × Nat)) (m : Memory) (fits : ∀ r ∈ rs, r.2 < 13) :
      (rs.foldl (fun mem (r,i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i*8))
        (s.reg r)) m).read8 a = m.read8 a := by
    induction rs generalizing m with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (fun q h => fits q (List.mem_cons_of_mem _ h))]
      apply read8_write64_outside_ne
      intro j
      have bound := fits r (by simp)
      simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using off (r.2*8+j.val) (by omega)
  rw [(open_frame s).memory,saveFrame]
  exact keep _ _ (by decide +kernel)


variable {s : CPU} {f : Frame} {p : LeafPlan f} {a : Config}

structure Launch (p : LeafPlan f) (s : CPU) (a : Config) : Prop where
  matchFrame : frame s = f
  config : Slice s.mem f.config 152 a.byte
  saved : ∀ i < 152, Outside s (f.config + BitVec.ofNat 64 i)
  apart : OutsideStage p f.config 152

theorem Launch.stage (h : Launch p s a) : Staging f (startCPU s) := by
  rw [← h.matchFrame]
  exact first s

theorem Launch.outside (_h : Launch p s a) (q : Address) (off : Outside s q) :
    (startCPU s).mem.read8 q = s.mem.read8 q := by
  exact preserved s q off

theorem Launch.data (h : Launch p s a) : Slice (startCPU s).mem f.config 152 a.byte :=
  fun i hi => (h.outside _ (h.saved i hi)).trans (h.config i hi)

theorem Launch.key {g : ZeroLoan p .stage (startCPU s)} {tr u}
    (h : Launch p s a) (run : ZeroRun g 2096 u tr) :
    Slice (evalArgs keyArgs u).mem f.config 152 a.byte :=
  h.stage.config run h.apart h.data

end Discv5.Init.RISCV64
