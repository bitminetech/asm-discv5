import ImportedProofs.Discv5PacketEncode.X86_64CipherCertified

namespace Discv5.PacketEncode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.Linked (LinkedSchedule Family)
open Crypto.AES128CTR.X86_64 (CtrScheduledRun)

variable {base : Val} {outer inner loan : BorrowScope} {tick : Nat}
    {s t : Cpu} {auth : Authority} {events : List Crypto.X86_64.Event}

private theorem parent_grants {op : Instr} {accesses}
    (grants : PermittedAccesses (narrow loan auth) s op accesses) :
    PermittedAccesses auth s op accesses := by
  refine ⟨fun p h => ⟨(grants.1 p h).1,(grants.1 p h).2.1⟩,?_⟩
  intro a member p h
  obtain ⟨canonical,ok⟩ := grants.2 a member p h
  refine ⟨canonical,?_⟩
  by_cases write : a.write = true
  · rw [if_pos write] at ok ⊢
    exact ok.1
  · rw [if_neg write] at ok ⊢
    exact ok.1

theorem ctr_schedule_parent {start : Nat} (peer : Peer outer) (inside : Delegation outer inner)
    (run : CtrScheduledRun base (narrow loan auth) (childPeer peer start inside) tick s events t) :
    CtrScheduledRun base auth peer (start + tick) s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants safe _ ih =>
    exact .step live fetched form seen (parent_grants grants) safe ih

theorem gcm_schedule_parent {Image : Type} {family : Family Image} {start : Nat}
    (peer : Peer outer) (inside : Delegation outer inner)
    (run : LinkedSchedule family (narrow loan auth) (childPeer peer start inside) tick s events t) :
    LinkedSchedule family auth peer (start + tick) s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants _ ih =>
    exact .step live fetched form seen (parent_grants grants) ih

end Discv5.PacketEncode.X86_64
