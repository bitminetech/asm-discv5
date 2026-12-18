import ImportedProofs.Discv5OnMessagePacket.RISCV64MintMap
import ImportedProofs.Discv5OnMessagePacket.MintLoans
import ImportedProofs.Discv5OnMessagePacket.RISCV64Reply

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind (slotCount slotSize)

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.RISCV64 (Arguments reply_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

structure PacketHost (l : Layout) (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (copy : Discv5.Copy.RISCV64.Placement) (store : Discv5.StoreBE.RISCV64.Placement)
    (linked : LinkedImage) (s : CPU) (m : RegisterMachine) : Prop where
  authority : PeerPlatform layout ordinary m s
  mapping : ∀ a, p.physical a = layout.backing a
  loaded : WrapperLoaded (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) 220 = true
  returnOutside : ¬InLoans (codeLoans linked) (s.reg 1)
  returnEven : (s.reg 1).toNat % 2 = 0
  observes : ∀ a, protectedAddress linked s a → layout.observed a
  owned : ∀ a, InLoans (writeLoans s) a → layout.owned (layout.backing a)
  ownedOnly : ∀ phys, layout.owned phys → ∃ a, InLoans (writeLoans s) a ∧ layout.backing a = phys
  unique : ∀ a, InLoans (writeLoans s) a → ∀ b, layout.observed b →
    layout.backing b = layout.backing a → b = a
  canRead : ∀ a, InLoans (readLoans linked s ++ [wholeStack s, counter s]) a →
    s.mem.canRead a 1 = true
  canWrite : ∀ a, InLoans (writeLoans s) a → s.mem.canWrite a 1 = true
  constant : ∀ i : Fin 6,
    s.mem.read8 (protocolAddress (wrappedAddress linked) + BitVec.ofNat 64 i.val) = Image.protocol[i.val]!
  copyPlatform : CopyPlatform layout ordinary linked s m copy
  copyImage : CopyImage linked s
  digest : DigestPlatform layout ordinary linked s m copy
  random : DrawImages linked s
  find : FindPlatform linked s p m ordinary
  findImages : FindImages linked s
  storePlatform : StorePlatform layout ordinary linked s m store
  storeImage : StoreImage linked s
  protocol : (protocolLoan linked).Valid
  code : ∀ q, InLoans (codeLoans linked) q ∨ (protocolLoan linked).Contains q ∨
    (⟨s.reg 1,1⟩ : Region).Contains q → ¬l.stack.Contains q ∧ ¬l.stateArea.Contains q

theorem packet_entry {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {copy : Discv5.Copy.RISCV64.Placement} {store : Discv5.StoreBE.RISCV64.Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .riscv64) (hj : j < 32)
    (args : Arguments l.scratch.base (challengeSlot l j).base m .create)
    (data : ChallengeView l i (afterProbe i) (Discv5.PacketEncode.RISCV64.ramView p m))
    (native : VirtualState layout m s) (pc : s.pc = wrappedAddress linked)
    (ptr : (s.reg 2) = l.sp - 112#64) (aligned : (s.reg 2).toNat % 16 = 0)
    (host : PacketHost l layout ordinary p copy store linked s m) :
    Context layout ordinary p copy store linked s m := by
  obtain ⟨work,selected⟩ := reply_args (.inl rfl) args native
  have state : cpuRoot s = l.state := by
    have word := mapped_word_eq (p := p) native host.mapping (s.reg 10 + 8#64) (by
      intro k hk
      apply host.observes
      refine ⟨rootLoan s,?_,?_⟩
      · simp only [readLoans,dataLoans,List.mem_append,List.mem_cons]
        exact .inl (.inl (.inl (.inl trivial)))
      · rw [rootLoan,work]
        have ok := (OnMessagePacket.challenge_areas valid).2.2.2.2.1.1
        exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok k hk)
    rw [cpuRoot,← word,work,← Discv5.PacketEncode.RISCV64.view_word]
    exact data.state
  obtain ⟨enough,frame⟩ := stack_slice valid (s.reg 2) 112 800 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have loans := mint_loans valid hj frame
  have write (q : Addr) (h : InLoans (writeLoans s) q) :
      MintWrite l j (childArea (s.reg 2) 800) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [writeLoans,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slot,selected] at hit
      exact .inr (.inl hit)
    · rw [counter,state] at hit
      exact .inr (.inr hit)
  have away (q : Addr) (out : InLoans (writeLoans s) q) (external : InLoans (codeLoans linked) q ∨
      (protocolLoan linked).Contains q ∨ (⟨s.reg 1,1⟩ : Region).Contains q) : False := by
    rcases loans.exclusive q (write q out) with st|area
    · exact (host.code q external).1 st
    · exact (host.code q external).2 area
  have inputOk : ∀ span ∈ dataLoans linked s, span.Valid ∧
      ∀ q, InLoans (writeLoans s) q → ¬span.Contains q := by
    intro span mem
    simp only [dataLoans,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [rootLoan,work]
      exact ⟨loans.root,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 8) (len := 8) (by decide) (by decide) hit)⟩
    · rw [clockLoan,work]
      exact ⟨loans.clock,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 24) (len := 8) (by decide) (by decide) hit)⟩
    · rw [endpointLoan,work]
      exact ⟨loans.endpoint,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 32) (len := 32) (by decide) (by decide) hit)⟩
    · rw [nonceLoan,work]
      exact ⟨loans.nonce,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 152) (len := 12) (by decide) (by decide) hit)⟩
    · rw [senderLoan,work]
      exact ⟨loans.sender,fun q out hit => loans.separate q (write q out)
        (mint_read valid (off := 176) (len := 32) (by decide) (by decide) hit)⟩
    · rw [randomKey,state]
      exact ⟨loans.key,fun q out hit => loans.separate q (write q out)
        (.inr (.inl hit))⟩
    · rw [nodeTable,cpuTable,state]
      exact ⟨loans.nodes,fun q out hit => loans.separate q (write q out)
        (.inr (.inr hit))⟩
    · exact ⟨host.protocol,fun q out hit => away q out (.inr (.inl hit))⟩
  have separated : ∀ q, InLoans (writeLoans s) q → ¬InLoans (readLoans linked s) q := by
    rintro q out ⟨span,mem,hit⟩
    simp only [readLoans,List.mem_append,List.mem_singleton] at mem
    rcases mem with (h|h)|rfl
    · exact (inputOk span h).2 q out hit
    · exact away q out (.inl ⟨span,h,hit⟩)
    · exact away q out (.inr (.inr hit))
  refine ⟨?_,by rw [work]; exact valid.scratch.2,
    by rw [selected]; exact (challenge_slot valid hj).2.1.2,
    by rw [state]; exact valid.state.2,
    host.copyPlatform,host.copyImage,host.digest,host.random,host.find,host.findImages,
    host.storePlatform,host.storeImage⟩
  refine ⟨native,
    host.authority,
    host.mapping,
    pc,
    host.loaded,
    host.executable,
    enough,
    aligned,
    by rw [work]; exact loans.scratch,
    by rw [state]; exact loans.state,
    by rw [cpuTable,state]; exact loans.table,
    fun span h => (inputOk span h).1,
    by rw [slot,selected]; exact loans.slot,
    by rw [counter,state]; exact loans.cursor,
    separated,
    ?_,
    host.returnOutside,
    host.returnEven,
    host.observes,
    host.owned,
    host.ownedOnly,
    host.unique,
    host.canRead,
    host.canWrite,
    host.constant⟩
  rw [writeLoans,slot,counter,selected,state]
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · intro b mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact fun q h k => loans.stackSlot q ⟨h,k⟩
    · exact fun q h k => loans.stackCounter q ⟨h,k⟩
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun q h k => loans.slotCounter q ⟨h,k⟩
  · simp

end Discv5.ChallengeNew.RISCV64
