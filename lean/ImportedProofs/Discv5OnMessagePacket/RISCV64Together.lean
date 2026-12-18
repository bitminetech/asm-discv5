import ImportedProofs.Discv5OnMessagePacket.RISCV64DispatchPair

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)
open RequestDispatch (Prefix)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

inductive Paired (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) (i j : Input) :
    Part Access → Machine × Machine → Event × Event → Machine × Machine → Prop where
  | native {s s' t t' ops} :
      Paired c c' i j (.native ops) (s,s') (.native ops,.native ops) (t,t')
  | session {s s' t t' xs} (result : t.regs.get? .x10 = t'.regs.get? .x10) :
      Paired c c' i j .session (s,s') (.session xs,.session xs) (t,t')
  | decrypt {s s' t t' k xs ys} (agree : OpenTrace (.decrypt xs) (.decrypt ys)) :
      Paired c c' i j (.decrypt k) (s,s') (.decrypt xs,.decrypt ys) (t,t')
  | dispatch {s s' t t' k xs ys} (agree : DispatchPair c c' i k s s' t t' xs ys) :
      Paired c c' i j (.dispatch k) (s,s') (.dispatch xs,.dispatch ys) (t,t')
  | scan {s s' t t' pass xs} (result : t.regs.get? .x10 = t'.regs.get? .x10) :
      Paired c c' i j (.scan pass) (s,s') (.scan xs,.scan xs) (t,t')
  | create {s s' t t' k xs ys} (agree : MintPair c c' s s' t t' xs ys) :
      Paired c c' i j (.create k) (s,s') (.create xs,.create ys) (t,t')
  | send {s s' t t' k issue xs ys} (agree : SendPair c c' i j k issue s s' t t' xs ys) :
      Paired c c' i j (.send k issue) (s,s') (.send xs,.send ys) (t,t')

def Coupled (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) (i j : Input)
    (op : Part Access) (start : Machine × Machine) (events : Event × Event) (stop : Machine × Machine) :=
  Audit c i op start.1 events.1 stop.1 ∧ Audit c' j op start.2 events.2 stop.2 ∧
    Paired c c' i j op start events stop

theorem pair_one (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (op : Part Access) (s s' : Machine) (e f : Event) (t t' : Machine)
    (before : Prefix (Step c i) ((route linked l initial).parts i) initial op s)
    (prior : Prefix (Step c' j) ((route linked l initial).parts i) other op s')
    (first : Audit c i op s e t) (second : Audit c' j op s' f t') :
    Coupled c c' i j op (s,s') (e,f) (t,t') := by
  refine ⟨first,second,?_⟩
  rw [same_parts a b same] at prior
  have seen : Both c c' i j op s s' := ⟨before,prior⟩
  cases op with
  | native => cases first; cases second; exact .native
  | session =>
    cases first with
    | session entry path _ _ =>
    cases second with
    | session entry' path' _ _ =>
      have publicArgs := same.session _ _ seen
      have eq := (RISCV64.discv5_session_find.equal.publicTrace _ _ _ _ _ _ _ _ _
        entry entry' publicArgs path path').1
      have result := RISCV64.discv5_session_find.equal.disclosure _ _ _ _ _ _ _ _ _
        entry entry' publicArgs path path'
      rw [eq]
      exact .session result
  | scan pass =>
    cases first with
    | scan entry path _ _ =>
    cases second with
    | scan entry' path' _ _ =>
      have publicArgs := same.scan _ _ _ seen
      have eq := (RISCV64.discv5_challenge_find.equal.publicTrace _ _ _ _ _ _ _ _ _
        entry entry' publicArgs path path').1
      have result := RISCV64.discv5_challenge_find.equal.disclosure _ _ _ _ _ _ _ _ _
        entry entry' publicArgs path path'
      rw [eq]
      exact .scan result
  | decrypt k =>
    have aligned := open_pair a b same.deployment same.visible (decryption_hit seen.member) first second
    cases first; cases second
    exact .decrypt aligned
  | dispatch k =>
    have left := first
    have right := second
    cases first; cases second
    exact .dispatch (dispatch_pair a same seen left right)
  | create k =>
    have left := first
    have right := second
    cases first; cases second
    exact .create (mint_pair same seen left right)
  | send k issue =>
    have left := first
    have right := second
    cases first; cases second
    exact .send (send_pair a b same seen left right)

theorem paired {es fs} (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (left : Execution c i es t) (right : Execution c' j fs t') :
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((route linked l initial).parts i) (initial,other) (es.zip fs) (t,t') := by
  have one := ((packet_complete a).2 _ _ left).1
  have two := ((packet_complete b).2 _ _ right).1
  rw [← same_parts a b same] at two
  exact ⟨one.length.trans two.length.symm,(local_trace one).trans (local_trace two).symm,
    pair_suffix raw_step raw_step (pair_one a b same) (before := []) rfl (.nil _) (.nil _) one two⟩

end Discv5.OnMessagePacket.RISCV64
