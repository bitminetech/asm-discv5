import ImportedProofs.Discv5OnMessagePacket.X86_64MintMap
import ImportedProofs.Discv5OnMessagePacket.MintLoans
import ImportedProofs.Discv5OnMessagePacket.X86_64Reply
import ImportedProofs.Discv5OnMessagePacket.X86_64Search

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.X86_64 (Arguments create_args)
open SendMessage (Layout)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

structure PacketHost (l : Layout) (s : Cpu) (sha : Val) (d : UInt32) (authority : Authority) : Prop where
  coreBase : 0x25b0 ≤ s.rip.toNat
  codeValid : ∀ r ∈ codeRegions s sha, r.Valid
  codeSeparate : (codeRegions s sha).Pairwise Region.Disjoint
  externalReturn : ¬InRegions (codeRegions s sha) (continuation s)
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.executable (continuation s)
  canonicalBytes : ∀ p, (scope s sha).protected p → canonical p = true
  readable : ∀ p, InRegions (dataRegions s ++ codeRegions s sha ++ [stackBytes s, counterBytes s]) p →
    authority.readable p
  executable : ∀ p, InRegions (codeRegions s sha) p → authority.executable p
  writable : ∀ p, (scope s sha).exclusive p → authority.writable p
  wrapper : imageLoaded s.rip s.mem
  copy : Copy.X86_64.ImageLoaded (copyBase s.rip) s.mem
  random : Random.X86_64.Loaded (randomBase s.rip) d s.mem
  shaLoaded : Crypto.X86_64.ImageLoaded sha s.mem
  nodeFind : NodeFind.X86_64.ImageLoaded (nodeFindBase s.rip) s.mem
  compare : Discv5.Model.ByteEqual.X86_64.ImageLoaded
    (NodeFind.X86_64.target (nodeFindBase s.rip)) s.mem
  store : StoreBE.X86_64.ImageLoaded (storeBase s.rip) s.mem
  relocations : Random.X86_64.DirectCall (randomBase s.rip) sha d
  constant : ∀ i : Fin 6, s.mem.read (protocolAddress s.rip + BitVec.ofNat 64 i.val) =
    Image.protocol[i.val]!
  protocol : (protocolBytes s.rip).Valid
  code : ∀ q, InRegions (codeRegions s sha) q ∨ (protocolBytes s.rip).Contains q ∨
    (⟨continuation s,1⟩ : Region).Contains q → ¬l.stack.Contains q ∧ ¬l.stateArea.Contains q

theorem packet_entry {s : Cpu} {sha : Val} {d : UInt32} {authority : Authority}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .x86_64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base s .create)
    (data : ChallengeView l i (afterProbe i) (byteView s.mem))
    (live : s.ms = none) (forward : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64) (aligned : s.regs.rsp.toNat % 16 = 8)
    (host : PacketHost l s sha d authority) :
    Entry s sha d authority := by
  obtain ⟨work,selected,state⟩ := create_args args data
  obtain ⟨enough,frame⟩ := stack_slice valid s.regs.rsp 64 728 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have loans := mint_loans valid hj frame
  have write (q : Val) (h : (scope s sha).exclusive q) :
      MintWrite l j (childArea s.regs.rsp 728) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slotLoan,selected] at hit
      exact .inr (.inl hit)
    · rw [counterBytes,counterAddress,state] at hit
      exact .inr (.inr hit)
  have away (q : Val) (out : (scope s sha).exclusive q) (external : InRegions (codeRegions s sha) q ∨
      (protocolBytes s.rip).Contains q ∨ (⟨continuation s,1⟩ : Region).Contains q) : False := by
    rcases loans.exclusive q (write q out) with st|area
    · exact (host.code q external).1 st
    · exact (host.code q external).2 area
  obtain ⟨_,_,_,retValid,retIn,_⟩ := SendMessage.X86_64.packet_find_frame valid arch ptr
  have ret (q : Val) (out : (scope s sha).exclusive q) (hit : (returnBytes s).Contains q) : False := by
    rcases write q out with st|cell|ct
    · have base : (s.regs.rsp - 728#64).toNat = s.regs.rsp.toNat - 728 :=
        BitVec.toNat_sub_of_le enough
      change _ ∧ q.toNat < (s.regs.rsp - 728#64).toNat + 728 at st
      change s.regs.rsp.toNat ≤ q.toNat ∧ _ at hit
      omega
    · exact valid.stackState q ⟨retIn _ hit,(challenge_slot valid hj).1.2 _ cell⟩
    · have sub : SendMessage.Within l.cursor l.stateArea :=
        SendMessage.offset_within valid.state.1 (by change 144+8 ≤ 245392; decide) (by decide)
      exact valid.stackState q ⟨retIn _ hit,sub.2 _ ct⟩
  have inputOk : ∀ span ∈ dataRegions s, span.Valid ∧
      ∀ q, (scope s sha).exclusive q → ¬span.Contains q := by
    intro span mem
    simp only [dataRegions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · exact ⟨retValid,ret⟩
  have separated : ∀ q, (scope s sha).exclusive q → ¬(scope s sha).shared q := by
    rintro q out ⟨span,mem,hit⟩
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with (h|h)|rfl
    · exact (inputOk span h).2 q out hit
    · exact away q out (.inl ⟨span,h,hit⟩)
    · exact away q out (.inr (.inr hit))
  refine ⟨live,
    forward,
    host.coreBase,
    enough,
    aligned,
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
    host.externalReturn,
    host.returnCanonical,
    host.returnExecutable,
    host.canonicalBytes,
    host.readable,
    host.executable,
    host.writable,
    host.wrapper,
    host.copy,
    host.random,
    host.shaLoaded,
    host.nodeFind,
    host.compare,
    host.store,
    host.relocations,
    host.constant⟩

end Discv5.ChallengeNew.X86_64
