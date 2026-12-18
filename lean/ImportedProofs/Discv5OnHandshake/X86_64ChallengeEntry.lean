import ImportedProofs.Discv5OnHandshake.X86_64ChallengeMap
import ImportedProofs.Discv5OnMessagePacket.X86_64ChallengeEntry
import ImportedProofs.Discv5OnMessagePacket.ChallengeAreas
import ImportedProofs.Discv5OnMessagePacket.X86_64Search

namespace Discv5.ChallengeFind.X86_64
open X86 Discv5.Baseline
open Crypto.X86_64 (byteView)
open OnHandshake (ChallengeView probe timestamp)
open OnMessagePacket (challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice)
open SendMessage (Layout)
open OnHandshake.X86_64 (ChallengeArgs challenge_map)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

theorem handshake_entry {authority : Authority} {s : Cpu} {l : Layout} {d : SendMessage.Input}
    {i : OnHandshake.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (args : ChallengeArgs l s)
    (data : ChallengeView l i (byteView s.mem))
    (live : s.ms = none) (df : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64)
    (aligned : s.regs.rsp.toNat % 16 = 8)
    (host : PacketHost l authority s) : Entry authority s := by
  obtain ⟨work,sender,udp,state,tab,addr,_⟩ := challenge_map args data
  obtain ⟨ctxFit,tabFit,nonzero,tableAlign,ctxArea,clockArea,idArea,epArea,ctxAlign,clockAlign⟩ :=
    challenge_areas valid
  obtain ⟨lower,area⟩ := stack_slice valid s.regs.rsp 64 80 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have sub : ∀ q, (stack s).Contains q → l.stack.Contains q := area.2
  have outside := fun q h => (host.code q h).1
  rw [← work] at ctxFit
  rw [← state] at tabFit
  rw [← tab] at nonzero
  have idValid : (needleLoan s).Valid := by rw [needleLoan,sender]; exact idArea.1
  have epValid : (endpointLoan s).Valid := by rw [endpointLoan,udp]; exact epArea.1
  have ctxIn : ∀ q, (contextLoan s).Contains q → l.scratch.Contains q := by
    rw [contextLoan,context,work]
    exact ctxArea.2
  have clockIn : ∀ q, (clockLoan s).Contains q → l.scratch.Contains q := by
    rw [clockLoan,clockAddress,work]
    exact clockArea.2
  have idIn : ∀ q, (needleLoan s).Contains q → l.scratch.Contains q := by
    rw [needleLoan,sender]
    exact idArea.2
  have epIn : ∀ q, (endpointLoan s).Contains q → l.scratch.Contains q := by
    rw [endpointLoan,udp]
    exact epArea.2
  have tableIn : ∀ q, (tableLoan s).Contains q → l.stateArea.Contains q := by
    rw [tableLoan,tab]
    exact (challenge_table valid).1.2
  have markerIn (k : Nat) (hk : k < slotCount) :
      ∀ q, (sentLoan s k).Contains q → l.stateArea.Contains q := by
    rw [sentLoan,sentAddress,addr]
    exact (marker_inside valid hk).2
  obtain ⟨_,_,_,retValid,retIn,_⟩ := SendMessage.X86_64.packet_find_frame valid arch ptr
  have retSep : (stack s).Disjoint (returnSlot s) := by
    intro q h target
    have lo : (s.regs.rsp-80#64).toNat = s.regs.rsp.toNat - 80 :=
      BitVec.toNat_sub_of_le lower
    change _ ∧ q.toNat < (s.regs.rsp-80#64).toNat + 80 at h
    change s.regs.rsp.toNat ≤ q.toNat ∧ _ at target
    omega
  refine ⟨live,
    host.callerImage,
    host.calleeImage,
    host.callerCodeValid,
    host.calleeCodeValid,
    host.calleeBelow,
    host.separateCode,
    lower,
    aligned,
    df,
    retValid,
    ctxFit,
    idValid,
    epValid,
    tabFit,
    host.callerExecutable,
    host.calleeExecutable,
    fun q h => host.read _ (.inr (.inl (clockIn q h))),
    fun q h => host.read _ (.inr (.inl (ctxIn q h))),
    fun q h => host.read _ (.inr (.inl (idIn q h))),
    fun q h => host.read _ (.inr (.inl (epIn q h))),
    fun q h => host.read _ (.inr (.inr (tableIn q h))),
    fun k hk q h => host.write _ (.inr (markerIn k hk q h)),
    ?_,
    nonzero,
    fun q h => host.read _ (.inl (sub q h)),
    fun q h => host.write _ (.inl (sub q h)),
    fun q h => host.read _ (.inl (retIn q h)),
    ?_,
    host.returnCanonical,
    host.returnExecutable,
    host.returnSeparate⟩
  · intro k hk q h
    have st := markerIn k hk q h
    have far := fun x => valid.stateScratch q ⟨st,x⟩
    exact ⟨fun z => (host.code q (.inl z)).2 st,fun z => (host.code q (.inr z)).2 st,
      fun z => far (ctxIn q z),fun z => far (idIn q z),fun z => far (epIn q z),
      fun z => far (clockIn q z),fun z => valid.stackState q ⟨retIn q z,st⟩⟩
  · intro q h
    have st := sub q h
    have far := fun x => valid.stackScratch q ⟨st,x⟩
    exact ⟨fun z => outside q (.inl z) st,fun z => outside q (.inr z) st,
      fun z => far (ctxIn q z),fun z => far (idIn q z),
      fun z => valid.stackState q ⟨st,tableIn q z⟩,retSep q h,
      fun z => far (epIn q z),fun z => far (clockIn q z)⟩

end Discv5.ChallengeFind.X86_64
