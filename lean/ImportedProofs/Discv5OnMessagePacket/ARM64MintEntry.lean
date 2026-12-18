import ImportedProofs.Discv5OnMessagePacket.ARM64MintMap
import ImportedProofs.Discv5OnMessagePacket.MintLoans
import ImportedProofs.Discv5OnMessagePacket.ARM64Reply

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)


open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.ARM64 (Arguments create_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

structure PacketHost (l : Layout) (s : State) (sha : Word) (calls : Random.ARM64.BranchWords) : Prop where
  coreBase : 0x26a0 ≤ s.pc.toNat
  codeValid : ∀ r ∈ codeRegions s sha, r.Valid
  codeSeparate : (codeRegions s sha).Pairwise Region.Disjoint
  linkOutside : ¬InRegions (codeRegions s sha) (s.readReg64 .lr)
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  linkExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  reads : ∀ p, InRegions (dataRegions s ++ [stackBytes s, counterBytes s]) p →
    s.mem.canRead p 1 = true
  writes : ∀ p, (scope s sha).exclusive p → s.mem.canWrite p 1 = true
  wrapper : (program s.pc).CodeLoaded s.mem
  copy : Copy.ARM64.ImageLoaded (copyBase s.pc) s.mem
  random : (Random.ARM64.program (randomBase s.pc) calls).CodeLoaded s.mem
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem
  nodeFind : NodeFind.ARM64.ImageLoaded (nodeFindBase s.pc) s.mem
  compare : Discv5.Model.ByteEqual.ARM64.ImageLoaded (NodeFind.ARM64.target (nodeFindBase s.pc)) s.mem
  store : StoreBE.ARM64.HasImage (storeBase s.pc) s.mem
  relocations : Random.ARM64.Relocations (randomBase s.pc) sha (copyBase s.pc) calls
  constant : ∀ i : Fin 6, s.mem.read8 (protocolAddress s.pc + BitVec.ofNat 64 i.val) =
    Image.protocol[i.val]!
  protocol : (protocolBytes s.pc).Valid
  code : ∀ q, InRegions (codeRegions s sha) q ∨ (protocolBytes s.pc).Contains q ∨
    (⟨s.readReg64 .lr,4⟩ : Region).Contains q → ¬l.stack.Contains q ∧ ¬l.stateArea.Contains q

theorem packet_entry {s : State} {sha : Word} {calls : Random.ARM64.BranchWords}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .arm64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) s.mem)
    (live : s.status = .Running)
    (ptr : s.sp = l.sp - 96#64) (aligned : s.sp.toNat % 16 = 0)
    (host : PacketHost l s sha calls) :
    Entry s sha calls := by
  obtain ⟨work,selected,state⟩ := create_args args data
  obtain ⟨enough,frame⟩ := stack_slice valid s.sp 96 704 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have loans := mint_loans valid hj frame
  have write (q : Word) (h : (scope s sha).exclusive q) :
      MintWrite l j (childArea s.sp 704) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slotLoan,selected] at hit
      exact .inr (.inl hit)
    · rw [counterBytes,counterAddress,state] at hit
      exact .inr (.inr hit)
  have away (q : Word) (out : (scope s sha).exclusive q) (external : InRegions (codeRegions s sha) q ∨
      (protocolBytes s.pc).Contains q ∨ (⟨s.readReg64 .lr,4⟩ : Region).Contains q) : False := by
    rcases loans.exclusive q (write q out) with st|area
    · exact (host.code q external).1 st
    · exact (host.code q external).2 area
  have inputOk : ∀ span ∈ dataRegions s, span.Valid ∧
      ∀ q, (scope s sha).exclusive q → ¬span.Contains q := by
    intro span mem
    simp only [dataRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [rootBytes,rootAddress,work]
      exact ⟨loans.root,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 8) (len := 8) (by decide) (by decide) hit)⟩
    · rw [clockBytes,clockAddress,work]
      exact ⟨loans.clock,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 24) (len := 8) (by decide) (by decide) hit)⟩
    · rw [endpointBytes,endpointAddress,work]
      exact ⟨loans.endpoint,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 32) (len := 32) (by decide) (by decide) hit)⟩
    · rw [nonceBytes,nonceAddress,work]
      exact ⟨loans.nonce,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 152) (len := 12) (by decide) (by decide) hit)⟩
    · rw [senderBytes,senderAddress,work]
      exact ⟨loans.sender,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 176) (len := 32) (by decide) (by decide) hit)⟩
    · rw [keyBytes,keyAddress,state]
      exact ⟨loans.key,fun q out hit => loans.separate q (write q out)
        (.inr (.inl hit))⟩
    · rw [tableLoan,tableAddress,state]
      exact ⟨loans.nodes,fun q out hit => loans.separate q (write q out)
        (.inr (.inr hit))⟩
    · exact ⟨host.protocol,fun q out hit => away q out (.inr (.inl hit))⟩
  have separated : ∀ q, (scope s sha).exclusive q → ¬(scope s sha).shared q := by
    rintro q out ⟨span,mem,hit⟩
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (h|h)|rfl
    · exact (inputOk span h).2 q out hit
    · exact away q out (.inl ⟨span,h,hit⟩)
    · exact away q out (.inr (.inr hit))
  refine ⟨live,
    host.coreBase,
    enough,
    aligned,
    by rw [state]; exact valid.state.2,
    by rw [selected]; exact (challenge_slot valid hj).2.1.2,
    by rw [work]; exact valid.scratch.2,
    by rw [work]; exact loans.scratch,
    by rw [state]; exact loans.state,
    by rw [tableAddress,state]; exact loans.table,
    fun span h => (inputOk span h).1,
    host.codeValid,
    by rw [slotLoan,selected]; exact loans.slot,
    by rw [counterBytes,counterAddress,state]; exact loans.cursor,
    separated,
    by rw [slotLoan,selected]; exact loans.stackSlot,
    by rw [counterBytes,counterAddress,state]; exact loans.stackCounter,
    by rw [slotLoan,counterBytes,counterAddress,selected,state]; exact loans.slotCounter,
    host.codeSeparate,
    host.linkOutside,
    host.linkAligned,
    host.linkExecutable,
    host.reads,
    host.writes,
    host.wrapper,
    host.copy,
    host.random,
    host.shaLoaded,
    host.nodeFind,
    host.compare,
    host.store,
    host.relocations,
    host.constant⟩

end Discv5.ChallengeNew.ARM64
