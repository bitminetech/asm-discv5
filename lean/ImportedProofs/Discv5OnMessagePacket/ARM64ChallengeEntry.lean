import ImportedProofs.Discv5OnMessagePacket.ARM64ChallengeMap
import ImportedProofs.Discv5OnMessagePacket.ChallengeAreas

namespace Discv5.ChallengeFind.ARM64
open Arm64 Discv5.Baseline
open OnMessagePacket (ChallengeView challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice Pass)
open SendMessage (Layout)
open OnMessagePacket.ARM64 (Arguments challenge_map challenge_args)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

structure PacketHost (l : Layout) (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 7104 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  code : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q →
    ¬l.stack.Contains q ∧ ¬l.stateArea.Contains q
  clock : s.mem.canRead (l.scratch.base+24) 8 = true
  contextWord : s.mem.canRead (l.scratch.base+8) 8 = true
  read : ∀ q, l.scratch.Contains q ∨ l.stateArea.Contains q → s.mem.canRead q 1 = true
  markerRead : ∀ k < 32, s.mem.canRead ((challengeSlot l k).base + 64) 8 = true
  markerWrite : ∀ k < 32, s.mem.canWrite ((challengeSlot l k).base + 64) 8 = true

theorem packet_entry {s : State} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) s.mem)
    (live : s.status = .Running) (ptr : s.sp = l.sp - 96#64)
    (aligned : s.sp.toNat % 16 = 0)
    (host : PacketHost l s) : Entry s := by
  obtain ⟨work,sender,udp,state,tab,addr,_⟩ := challenge_map args data
  obtain ⟨ctxFit,tabFit,nonzero,tableAlign,ctxArea,clockArea,idArea,epArea,ctxAlign,clockAlign⟩ :=
    challenge_areas valid
  obtain ⟨lower,area⟩ := stack_slice valid s.sp 96 96 (by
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
  refine ⟨live,
    host.callerImage,
    host.calleeImage,
    host.callerValid,
    host.calleeValid,
    host.calleeBelow,
    host.separateCode,
    lower,
    aligned,
    host.stackRead,
    host.stackWrite,
    ctxFit,
    epValid,
    idValid,
    tabFit,
    nonzero,
    by rw [clockAddress,work]; exact host.clock,
    by rw [context,work]; exact host.contextWord,
    ?_,
    ?_,
    by intro k hk; rw [addr]; exact host.markerRead k hk,
    by intro k hk; rw [addr]; exact host.markerWrite k hk,
    ?_,
    ?_,
    fun q h st => outside q (.inl h) (sub q st),
    fun q h st => outside q (.inr h) (sub q st),
    fun q h st => valid.stackScratch q ⟨sub q st,clockIn q h⟩,
    fun q h st => valid.stackScratch q ⟨sub q st,ctxIn q h⟩,
    fun q h st => valid.stackScratch q ⟨sub q st,idIn q h⟩,
    fun q h st => valid.stackScratch q ⟨sub q st,epIn q h⟩,
    fun q h st => valid.stackState q ⟨sub q st,tableIn q h⟩,
    fun k hk q h code => host.code q (.inl code) |>.2 <| markerIn k hk q h,
    fun k hk q h code => host.code q (.inr code) |>.2 <| markerIn k hk q h,
    fun k hk q h hit => valid.stateScratch q ⟨markerIn k hk q h,clockIn q hit⟩,
    fun k hk q h hit => valid.stateScratch q ⟨markerIn k hk q h,ctxIn q hit⟩,
    fun k hk q h hit => valid.stateScratch q ⟨markerIn k hk q h,idIn q hit⟩,
    fun k hk q h hit => valid.stateScratch q ⟨markerIn k hk q h,epIn q hit⟩,
    host.returnOutside,
    host.returnAligned,
    host.returnExecutable⟩
  · intro j hj
    apply host.read
    left
    rw [sender]
    exact idArea.2 _ (caller_region_contains_offset _ idArea.1 j hj)
  · intro j hj
    apply host.read
    left
    rw [udp]
    exact epArea.2 _ (caller_region_contains_offset _ epArea.1 j hj)
  · intro k hk _ j hj
    rw [addr,BitVec.add_zero]
    have ok := (challenge_slot valid hk).1
    exact host.read _ (.inr (ok.2 _ (caller_region_contains_offset _ ok.1 j
      (by change j < 136; omega))))
  · intro k hk _ j hj
    rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
    have ok := (challenge_slot valid hk).1
    exact host.read _ (.inr (ok.2 _ (caller_region_contains_offset _ ok.1 (32+j)
      (by change 32+j < 136; omega))))

end Discv5.ChallengeFind.ARM64
