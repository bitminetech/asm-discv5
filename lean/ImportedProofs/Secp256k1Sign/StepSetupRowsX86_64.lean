import ImportedProofs.Secp256k1Sign.StepSetupDataX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {K L : Word → Prop} {x z : Cpu}

theorem Survey.events_origin (h : Survey P l A base s t i)
    (a : Permit P L K l A base s i) (ok : i.check = .ready es) :
    t.regs.r12 = s.regs.rdx := by
  have enough := ((ready_iff _ _).mp ok).1
  have frame := h.checked enough
  have f : Opened s (opened s) := open_frame s a.entry.live
  have test := a.entry.fetch.2.2.1
  have r : Range (testedScratch s) (scanning s) := range_effect _ a.entry.fetch.2.2.2.1
  refine frame.events.trans ?_
  rw [r.args,test]; exact f.events

def clockRows (s : Cpu) :=
  timeRows s.regs.rsi s.regs.rdi ++ storeRows s.regs.rdi s.regs.rcx

theorem Survey.clock_data (h : Survey P l A base s t i)
    (a : Permit P L K l A base s i) (ok : i.check = .ready es) :
    cursorData (clockTest ++ clockStores) t = clockRows s := by
  have ip := h.verdict
  rw [ok] at ip
  have orig := h.origins a ok
  have read := h.tick_origin a ok
  obtain ⟨_,_,live,_,_,regs⟩ := time_effect t base ip.1 h.live
  rw [cursorData_append,time_data _ h.live,store_data _ live,regs,clockRows,orig.root,read]
  change _ ++ storeRows t.regs.rbx t.regs.r13 = _
  rw [orig.root,orig.scratch]

theorem Seeded.queue_data_eq (seed : Seeded L l A base t x z i es)
    (h : Survey P l A base s t i) (a : Permit P L K l A base s i)
    (ok : i.check = .ready es) :
    cursorData queueCode z = queueRows s.regs.r8 s.regs.rdx := by
  rw [queue_data _ seed.frame.live,seed.frame.actions,seed.frame.events,
    (h.origins a ok).actions,h.events_origin a ok]

end Discv5.Step.X86_64
