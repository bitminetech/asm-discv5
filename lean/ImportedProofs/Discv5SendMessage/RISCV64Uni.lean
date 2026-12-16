import ImportedProofs.Discv5SendMessage.RISCV64Stream

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}


open Discv5.Random.RISCV64 (SamePublic ticks)
open Crypto.RISCV64.SailPort (stepScalar)

private theorem serial_unique {a b h k} {m n o : Machine} {count : Nat}
    (left : Scheduled a h m (List.replicate count none) n)
    (right : Scheduled b k m (List.replicate count none) o) : n = o := by
  induction count generalizing m with
  | zero => cases left; cases right; rfl
  | succ count ih =>
    rw [List.replicate_succ] at left right
    cases left with
    | @next _ u _ _ _ op ran rest =>
      cases right with
      | @next _ v _ _ _ op' ran' rest' =>
        change stepScalar.run m = .ok (some op) u at ran
        change stepScalar.run m = .ok (some op') v at ran'
        rw [ran] at ran'
        cases ran'
        exact ih rest rest'

private theorem same_arguments {a b ordinary copy linked x y}
    (left : Random.RISCV64.Boundary a ordinary copy linked x s)
    (right : Random.RISCV64.Boundary b ordinary copy linked y s) : SamePublic x y := by
  exact ⟨Option.some.inj ((left.entry.view.regs.gprs 2).symm.trans (right.entry.view.regs.gprs 2)),
    Option.some.inj ((left.entry.view.regs.gprs 10).symm.trans (right.entry.view.regs.gprs 10)),
    Option.some.inj ((left.entry.view.regs.gprs 11).symm.trans (right.entry.view.regs.gprs 11)),
    Option.some.inj ((left.entry.view.regs.gprs 12).symm.trans (right.entry.view.regs.gprs 12)),
    Option.some.inj ((left.entry.view.regs.gprs 1).symm.trans (right.entry.view.regs.gprs 1))⟩

variable {c : Context p l i code} {t u : Machine}

theorem Step.unique {b : Block} {x y : Event}
    (first : Step c b s x t) (other : Step c b s y u) : t = u ∧ x = y := by
  cases first with
  | body run len =>
    cases other with
    | body run' len' =>
      obtain ⟨eq,trace⟩ := run.segment_unique run' (len.trans len'.symm)
      exact ⟨eq,congrArg Event.body trace⟩
  | random entry run path =>
    cases other with
    | random entry' run' path' =>
      have same := same_arguments entry entry'
      have size := (same.start (linked := c.bind.linked)).length
      unfold ticks at path path'
      rw [size] at path
      refine ⟨serial_unique path path',?_⟩
      unfold ticks
      rw [size,run.native.public run'.native same]
  | copy entry run =>
    cases other with
    | copy _ run' =>
      obtain ⟨eq,trace⟩ := Copy.RISCV64.retires_first_unique run.retires run'.retires
        run.returns run'.returns run.first run'.first
      exact ⟨eq,congrArg Event.copy trace⟩
  | find entry run =>
    cases other with
    | find _ run' =>
      obtain ⟨eq,trace⟩ := SessionFind.RISCV64.Replay.unique entry run.1 run'.1 run.2 run'.2
      exact ⟨eq,congrArg Event.find trace⟩
  | storeBE _ run =>
    cases other with
    | storeBE _ run' =>
      obtain ⟨eq,trace⟩ := StoreBE.RISCV64.retires_first_unique run.retires run'.retires
        run.returns run'.returns run.first run'.first
      exact ⟨eq,congrArg Event.storeBE trace⟩
  | encode entry run =>
    cases other with
    | encode entry' run' =>
      have paired := RISCV64.discv5_packet_encode.equal.publicTrace.2.2
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry entry' rfl rfl rfl _ _ _ _ run run'
      exact ⟨PacketEncode.RISCV64.Execution.unique run run',congrArg Event.encode paired⟩
  | send entry run =>
    cases other with
    | send _ run' =>
      obtain ⟨_,_,_,_,_,_,_,_,only⟩ := RISCV64.discv5_send_packet.equal.termination _ _ _ _ entry
      obtain ⟨ends,events⟩ := only _ _ run
      obtain ⟨ends',events'⟩ := only _ _ run'
      exact ⟨ends.trans ends'.symm,congrArg Event.send (events.trans events'.symm)⟩

theorem execution_unique {xs ys : List Event}
    (left : Execution c s xs t) (right : Execution c s ys u) : t = u ∧ xs = ys :=
  Chain.unique (step := Step c) (fun a b => a.unique b) left right

end Discv5.SendMessage.RISCV64
