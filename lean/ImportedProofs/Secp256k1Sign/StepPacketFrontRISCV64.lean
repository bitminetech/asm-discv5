import ImportedProofs.Secp256k1Sign.StepPacketHostRISCV64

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

theorem FrontRun.step_frame {v u} (path : FrontRun r p b i m n o z v t u xs ys)
    (q : Addr) (away : OutsideCopies b layout.backing q) (stack : RecordChange.RISCV64.Outside r.initial q) :
    (toDecoder r.link r.initial.pc u).mem.read8 q = r.initial.mem.read8 q := by
  have a := path.copied
  have h := a.start.prepare a.first a.project a.view a.entry
  have start := (a.start.first.project a.first a.start.view a.start.endpoint).1
  rw [← a.project] at start
  have last := (h.next.project a.second a.view a.start.payload).1
  obtain ⟨_,_,_,_,_,_,_,_,saved⟩ := entry_shape r.link r.initial
  have old := RecordChange.RISCV64.preserved r.initial q stack
  rw [(RecordChange.RISCV64.open_frame r.initial).memory] at old
  rw [decoder_memory,path.project]
  refine Eq.trans (b := (toEndpoint r.link r.initial).mem.read8 q) ?_ ?_
  case refine_2 => rw [saved]; exact old
  refine away.keep (n := t.mem) (u := (toPayload r.link r.initial.pc (normalized t)).mem)
    a.start.valid start ?_ last
  rw [h.memory]

end Discv5.OnDatagram.RISCV64
