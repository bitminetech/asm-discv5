import ImportedProofs.Secp256k1Sign.PublicHashRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Discv5.Hash.RISCV64 (message_size)
open Discv5.IDVerify.RISCV64 (hashSHASteps hashSetupSteps)

def Prefix.Seen (h : Prefix layout ordinary linked env tick entered m previous final s
    domain challenge ephemeral before prior) (trace : List Access) : Prop :=
  ∃ earlier fourth digest, CopyPrefixReports h.past earlier ∧ CopyReports h.fourth fourth ∧
    HashReports (env := env) (tick := tick) h.hash digest ∧ trace = earlier ++ fourth ++ digest

theorem Prefix.reports (h : Prefix layout ordinary linked env tick entered m previous final s
    domain challenge ephemeral before prior) : ∃ trace, h.Seen trace := by
  obtain ⟨first,earlier⟩ := h.past.reports
  obtain ⟨last,fourth⟩ := h.fourth.reports
  obtain ⟨ready,entry,events,args,call,run,protectedEvents⟩ := h.hash.run
  exact ⟨_,first,last,_,earlier,fourth,⟨ready,entry,events,args,call,run,rfl,protectedEvents⟩,rfl⟩

theorem Prefix.Seen.within {h : Prefix layout ordinary linked env tick entered m previous final s
    domain challenge ephemeral before prior} {trace : List Access} (report : h.Seen trace) :
    ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨_,_,_,first,last,digest,rfl⟩ := report
  intro a ha
  rcases List.mem_append.mp ha with earlier | late
  · exact (List.mem_append.mp earlier).elim (first.within a) (last.within a)
  · exact digest.within a late

variable {layoutB : TranslatedMemory} {ordinaryB : Addr → Prop}
    {envB : Nat → Option (PeerWrite layoutB ordinaryB)} {tickB : Nat}
    {enteredB mB previousB finalB : RegisterMachine} {t domainB challengeB ephemeralB beforeB priorB : CPU}
    {scopeB : BorrowScope}


theorem Prefix.public
    (left : Prefix layout ordinary linked env tick entered m previous final s
      domain challenge ephemeral before prior)
    (right : Prefix layoutB ordinaryB linked envB tickB enteredB mB previousB finalB t
      domainB challengeB ephemeralB beforeB priorB)
    (same : PublicInput s t) :
    ∃ trace, left.Seen trace ∧ right.Seen trace ∧
      signBodyTick linked before tick - tick = signBodyTick linked beforeB tickB - tickB := by
  obtain ⟨_,firstA,lastA,digestA,earlierA,finalCopyA,digestReportA,rfl⟩ := left.reports
  obtain ⟨_,firstB,lastB,digestB,earlierB,finalCopyB,digestReportB,rfl⟩ := right.reports
  have fourthA := left.fourth
  have fourthB := right.fourth
  obtain ⟨_, _, seqA, pc1A, pc2A, pc3A, earlierEqA, copyEqA⟩ := earlierA.split finalCopyA
  obtain ⟨_, _, seqB, pc1B, pc2B, pc3B, earlierEqB, copyEqB⟩ := earlierB.split finalCopyB
  obtain ⟨trace1, trace2, trace3, trace4⟩ :=
    same.copies seqA seqB (pc1A.trans pc1B.symm) (pc2A.trans pc2B.symm) (pc3A.trans pc3B.symm)
  have prefixEqual : firstA = firstB := by
    rw [earlierEqA, earlierEqB, entry_observations linked s t same.pc same.stack, trace1, trace2, trace3]
  have lastEqual : lastA = lastB := by rw [copyEqA, copyEqB, trace4]
  have hashPair := same.hash (linked := linked) seqA seqB fourthA.pc fourthB.pc layout layoutB
  have hashArgsA := hash_arguments_from_copies seqA linked
  have hashArgsB := hash_arguments_from_copies seqB linked
  have digestEqual := digestReportA.public digestReportB (fourthA.pc.trans fourthB.pc.symm) hashPair hashArgsA.2.2.2.1
  refine ⟨_,⟨firstA,lastA,digestA,earlierA,finalCopyA,digestReportA,rfl⟩,
    ⟨firstB,lastB,digestB,earlierB,finalCopyB,digestReportB,?_⟩,?_⟩
  · rw [prefixEqual,lastEqual,digestEqual]
  · unfold signBodyTick signArgumentsTick hashBodyTick digestArgumentsTick hashSHASteps hashSetupSteps
    rw [message_size,message_size,hashArgsA.2.1,hashArgsB.2.1]
    omega

end Discv5.IDSign.RISCV64
