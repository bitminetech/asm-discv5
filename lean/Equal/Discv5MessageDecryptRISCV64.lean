import Requirements.Discv5MessageDecryptRISCV64

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.Baseline (AccessEvent DataRace)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

theorem machine_abi {layout : TranslatedMemory} {before after : RegisterMachine} {s t : CPU}
    (input : VirtualState layout before s) (exit : VirtualState layout after t) (abi : RestoredABI s t) :
    MachineABI before after := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [exit.regs.pc, input.regs.gprs, abi.pc]
  · rw [exit.regs.gprs, input.regs.gprs, abi.sp]
  · intro i hi
    rw [exit.regs.gprs, input.regs.gprs, abi.saved i hi]
  · intro r h
    rw [exit.regs.gprs, input.regs.gprs, abi.reserved r h]

theorem peer_no_race {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (event : AccessEvent) (peer : PeerWrite layout ordinary) :
    ¬DataRace (observedAccess layout event) (peerAccess peer) := by
  rintro ⟨p, ⟨_, reads | writes⟩ | ⟨writes, reads | own⟩⟩
  · exact reads
  · obtain ⟨v, seen, _, eq⟩ := ‹(observedAccess layout event).writes p›
    exact peer.apart v seen (eq.trans writes)
  · obtain ⟨v,seen,_,eq⟩ := reads
    exact peer.apart v seen (eq.trans writes)
  · obtain ⟨v,seen,_,eq⟩ := own
    exact peer.apart v seen (eq.trans writes)

theorem typed_result {c : Invocation} {v : ByteList} (ok : c.reference.2 = some v) :
    openTypedMessage c.packet.bytes c.header c.key c.capacity =
      some (EthLib.Networking.Discv5.Message.decode v.bytes) := by
  unfold openTypedMessage
  change (openMessage c.packet.bytes c.header c.key c.capacity).2 = some v at ok
  rw [ok]
  rfl

theorem failure_none {c : Invocation} (fail : c.reference.1 ≠ 0) : c.reference.2 = none := by
  unfold Invocation.reference openMessage at fail ⊢
  split_ifs at fail ⊢ <;> simp_all
  by_cases tag : Crypto.Reference.gcmTagMatches (Crypto.Reference.aes128Expand c.key) c.header.nonce
    (sealed c.packet.bytes c.header) c.header.associated <;> simp_all

theorem invocation_observations {a b : Invocation} {scheduleA : a.Schedule} {scheduleB : b.Schedule} {tickA tickB : Nat}
    {outA outB : RegisterMachine} {eventsA eventsB : List Access}
    (same : SamePublic a b) (left : a.Run scheduleA tickA eventsA outA) (right : b.Run scheduleB tickB eventsB outB) :
    eventsA = eventsB := by
  obtain ⟨links,cap,publicData⟩ := same
  have rightCaller := b.entry.caller
  unfold Invocation.Run at left right
  rw [← links, ← cap] at right rightCaller
  exact whole_observations_public publicData a.entry.caller rightCaller left right

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,_,result⟩ := execute_wrapper c.entry schedule tick
    exact ⟨events,final,out,run,view,result,fun _ ok => typed_result ok⟩
  abi := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,_,result⟩ := execute_wrapper c.entry schedule tick
    exact ⟨events,final,run,machine_abi c.entry.view view result.abi⟩
  memorySafety := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,frame,result⟩ := execute_wrapper c.entry schedule tick
    exact ⟨events,final,out,run,view,whole_borrows c.entry.caller run,frame,
      fun p seen apart => result.frame p seen (fun hit => apart (.inl hit)) (.inl (fun hit => apart (.inr hit)))⟩
  termination := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,_,result⟩ := execute_wrapper c.entry schedule tick
    obtain ⟨n,within,steps⟩ := whole_retirements run
    exact ⟨events,final,n,run,machine_abi c.entry.view view result.abi,within,steps⟩
  concurrency := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,_,result⟩ := execute_wrapper c.entry schedule tick
    exact ⟨events,final,out,run,view,result,fun e _ _ peer _ => peer_no_race (memoryEvent e) peer⟩
  publicTrace := by
    intro a b sa sb ta tb same
    obtain ⟨ea,la,_,ra,_,_,_,_⟩ := execute_wrapper a.entry sa ta
    obtain ⟨eb,lb,_,rb,_,_,_,_⟩ := execute_wrapper b.entry sb tb
    exact ⟨la,lb,ea,ra,(invocation_observations same ra rb).symm ▸ rb⟩
  disclosure := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,_,_,result⟩ := execute_wrapper c.entry schedule tick
    exact ⟨events,final,out,run,view,result,fun p hit no => result.frame p (.inr (.inr hit))
      (fun onStack => c.entry.caller.stackMessage p ⟨onStack,hit⟩) (.inr (failure_none no))⟩
  timing := by
    intro a b sa sb ta tb cost same
    obtain ⟨ea,la,_,ra,_,_,_,_⟩ := execute_wrapper a.entry sa ta
    obtain ⟨eb,lb,_,rb,_,_,_,_⟩ := execute_wrapper b.entry sb tb
    exact ⟨la,lb,ea,eb,ra,rb,congrArg (fun e : List Access => (e.map cost).sum) (invocation_observations same ra rb)⟩
  effects := by
    intro c schedule tick
    obtain ⟨events,final,out,run,view,sys,_,result⟩ := execute_wrapper c.entry schedule tick
    have grants := whole_borrows c.entry.caller run
    exact ⟨events,final,out,run,view,sys,result,fun e seen => (grants e seen).2.2⟩

end Discv5.MessageDecrypt.RISCV64

theorem RISCV64.discv5_message_decrypt.equal :
    Discv5.Baseline.Equal RISCV64.discv5_message_decrypt.requirements :=
  Discv5.MessageDecrypt.RISCV64.equal

#print axioms RISCV64.discv5_message_decrypt.equal
