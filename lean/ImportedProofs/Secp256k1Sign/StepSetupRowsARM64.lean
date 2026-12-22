import ImportedProofs.Secp256k1Sign.StepSetupDataARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {K L : Word → Prop} {x z : State}

theorem Survey.events_origin (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    (t.readReg64 .x21) = (s.readReg64 .x2) := by
  have enough := ((ready_iff _ _).mp ok).1
  have frame := h.checked enough
  have f : Opened s (opened s) := open_frame s a.entry.frame
  have test := a.entry.fetch.2.2.2.1
  have data := (a.survey.scan enough).stream
  have r : Range (testedScratch s) (scanning s) := range_effect _ data.offset data.size
  exact frame.events.trans ((r.args 21 (by decide) (by decide)).trans ((test.args 21 (by decide)).trans f.events))

def clockRows (s : State) :=
  timeRows (s.readReg64 .x1) (s.readReg64 .x0) ++ storeRows (s.readReg64 .x0) (s.readReg64 .x3)

theorem Survey.clock_data (h : Survey P l base s t i)
    (a : Permit P L K l base s i) (ok : i.check = .ready es) :
    cursorData (clockTest ++ clockStores) t = clockRows s := by
  have ip := h.verdict
  rw [ok] at ip
  have orig := h.origins a ok
  have read := h.tick_origin a ok
  have g := (a.commit t es h ok).prepare.clock
  have f := (time_effect t base ip.1 g.tick g.state).2.2
  have node : (runDecoded clockTest t).readReg64 .x19 = t.readReg64 .x19 := f.args 19 (by decide)
  rw [cursorData_append,time_data,store_data,node,f.args 22 (by decide),clockRows,orig.root,orig.scratch,read]

theorem Seeded.queue_data_eq (seed : Seeded L l base t x z i es)
    (h : Survey P l base s t i) (a : Permit P L K l base s i)
    (ok : i.check = .ready es) :
    cursorData queueCode z = queueRows (s.readReg64 .x4) (s.readReg64 .x2) := by
  rw [queue_data,seed.frame.actions,
    show z.readReg64 .x21 = t.readReg64 .x21 from seed.frame.events,
    (h.origins a ok).actions,h.events_origin a ok]

end Discv5.Step.ARM64
