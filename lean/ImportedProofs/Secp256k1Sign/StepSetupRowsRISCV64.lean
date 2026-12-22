import ImportedProofs.Secp256k1Sign.StepSetupDataRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {K L : Word → Prop} {x z : CPU}

theorem Survey.events_origin (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    (t.reg 19) = (s.reg 12) := by
  have enough := ((ready_iff _ _).mp ok).1
  have frame := h.checked enough
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [a.entry.pc])
  have test : Kept (opened s) (testedScratch s) := (scratch_effect _ base ip).2.2
  have r : Range (testedScratch s) (scanning s) := range_effect _
  exact frame.events.trans ((r.args 19 (by decide) (by decide)).trans ((test.args 19 (by decide)).trans f.events))

def clockRows (s : CPU) (len : Nat) :=
  timeRows (s.reg 11) (s.reg 10) (len-6) ++ storeRows (s.reg 10) (s.reg 13)

theorem Survey.clock_data (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    cursorData (clockOps t) t = clockRows s (clockOps t).length := by
  have ip := h.verdict
  rw [ok] at ip
  have orig := h.origins a ok
  have read := h.tick_origin a ok
  have f := (time_effect t base ip.1).2.2
  rw [clockOps,cursorData_append,time_data,store_data,f.node,f.args 20 (by decide),clockRows,
    orig.root,orig.scratch,read,List.length_append]
  rw [show (clockStores.map ordinary).length = 6 from rfl,Nat.add_sub_cancel]

theorem Seeded.queue_data_eq (seed : Seeded L l base t x z i es)
    (h : Survey P l base s t i) (a : Permit P L K l base s i)
    (ok : i.check = .ready es) :
    cursorData (queueCode.map ordinary) z = queueRows (s.reg 14) (s.reg 12) := by
  rw [queue_data,seed.frame.actions,seed.frame.events,
    (h.origins a ok).actions,h.events_origin a ok]

end Discv5.Step.RISCV64
