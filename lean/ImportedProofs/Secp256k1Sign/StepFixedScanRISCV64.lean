import ImportedProofs.Secp256k1Sign.StepFixedRISCV64
import ImportedProofs.Secp256k1Sign.StepScheduleRISCV64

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

open Discv5.Init.RISCV64 (Globals)
variable {u v z y : CPU}

theorem KeyRun.globals {p : Discv5.Bucket.RISCV64.Placement} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {m out : RegisterMachine} {trace : List OwnedKey.RISCV64.Access}
    (h : KeyRun l base s u n p layout m out trace) : Globals s u := by
  have abi := _root_.RISCV64.discv5_owned_key.equal.abi _ _ _ _ _ h.entry h.done
  apply (entry_globals l .ownedKey base s).trans
  intro r hr
  rcases hr with rfl | rfl
  · have k := abi.2.2.2.registers .x3 (by decide)
    have a := h.before.regs.gprs 3
    have b := h.after.regs.gprs 3
    rw [show readGpr m 3 = (m.regs.get? .x3).map id from rfl,Option.map_id] at a
    rw [show readGpr out 3 = (out.regs.get? .x3).map id from rfl,Option.map_id] at b
    exact Option.some.inj (b.symm.trans (k.trans a))
  · have k := abi.2.2.2.registers .x4 (by decide)
    have a := h.before.regs.gprs 4
    have b := h.after.regs.gprs 4
    rw [show readGpr m 4 = (m.regs.get? .x4).map id from rfl,Option.map_id] at a
    rw [show readGpr out 4 = (out.regs.get? .x4).map id from rfl,Option.map_id] at b
    exact Option.some.inj (b.symm.trans (k.trans a))

theorem RoundRun.globals (h : RoundRun l base b s p n t) : Globals s t := by
  apply h.visit.globals.trans
  cases h.tail with
  | skip _ => exact fun _ _ => rfl
  | call _ _ _ _ child _ resume => exact child.globals.trans resume.globals

theorem scan_globals {k} (h : Traversal (stopped l base b) (continued l base b) s p n t k) :
    Globals s t := by
  induction h with
  | finish last => exact last.2.globals
  | next step _ ih =>
    cases step with
    | advance _ _ _ r jump => exact r.globals.trans (jump.globals.trans ih)

theorem Survey.globals (h : Survey P l base s t i) : Globals s t := by
  obtain ⟨start,test,tail⟩ := h.run
  apply (start.globals.trans test.globals).trans
  split at tail
  · subst t
    exact fun _ _ => rfl
  · obtain ⟨range,_,_,scan,capacity,_⟩ := tail
    exact range.globals.trans ((scan_globals scan).trans capacity.globals)

theorem PreparedRun.globals {L} (h : PreparedRun L P l base s t i es) : Globals s t := by
  obtain ⟨_,r,q⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,done⟩ := r.path
  have seed : Globals _ _ := done.globals
  exact r.started.path.1.globals.trans ((entry_globals l .reseed base _).trans
    (seed.trans q.path.1.globals))

end Discv5.Step.RISCV64
