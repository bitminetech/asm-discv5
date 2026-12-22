import ImportedProofs.Secp256k1Sign.DatagramFinishRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

def Saved (s t : CPU) :=
  ∀ j < 104, t.mem.read8 (frameSP s + BitVec.ofNat 64 j) =
    (saveFrame s).read8 (frameSP s + BitVec.ofNat 64 j)

theorem decoder_memory (l : LinkLayout) (base : Word) (s : CPU) :
    (toDecoder l base s).mem = s.mem := by
  have step : (toDecoder l base s).mem = (applyArgs decodeArgs s).mem := by
    simp [toDecoder,entryState,CPU.put]
  exact step.trans (decode_effect s).2.1

theorem FrontRun.saved {v u} (path : FrontRun r p b i m n o z v t u xs ys)
    (away : ∀ j < 104, OutsideCopies b layout.backing (frameSP r.initial+BitVec.ofNat 64 j)) :
    Saved r.initial (toDecoder r.link r.initial.pc u) := by
  have a := path.copied
  have h := a.start.prepare a.first a.project a.view a.entry
  have start := (a.start.first.project a.first a.start.view a.start.endpoint).1
  rw [← a.project] at start
  have last := (h.next.project a.second a.view a.start.payload).1
  obtain ⟨_,_,_,_,_,_,_,_,saved⟩ := entry_shape r.link r.initial
  intro j hj
  rw [decoder_memory,path.project,← saved]
  refine (away j hj).keep (n := t.mem) (u := (toPayload r.link r.initial.pc (normalized t)).mem)
    a.start.valid start ?_ last
  rw [h.memory]

end Discv5.OnDatagram.RISCV64
