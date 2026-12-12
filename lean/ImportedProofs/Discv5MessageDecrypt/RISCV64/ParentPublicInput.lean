import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLocalPublic

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

structure PublicInput (s t : CPU) (a b : ByteList) (h j : Header)
    (k l : AES128Key) (capacity : Nat) : Prop where
  sp : s.reg 2#5 = t.reg 2#5
  header : s.reg 10#5 = t.reg 10#5
  key : s.reg 11#5 = t.reg 11#5
  packet : s.reg 12#5 = t.reg 12#5
  message : s.reg 13#5 = t.reg 13#5
  offset : a.offset = b.offset
  associated : h.associated.size = j.associated.size
  input : (sealed a.bytes h).size = (sealed b.bytes j).size
  success : (openMessage a.bytes h k capacity).1 = 0 ↔ (openMessage b.bytes j l capacity).1 = 0

theorem guard_sites_public {linked : LinkedImage} {s t : CPU}
    (count : (guardSites linked s).length = (guardSites linked t).length) :
    guardSites linked s = guardSites linked t := by
  unfold guardSites at count ⊢
  dsimp only at count ⊢
  split_ifs at count ⊢ <;> simp_all

theorem guard_paths_public {linked : LinkedImage} {s t : CPU} {a b : ByteList} {h j : Header}
    {k l : AES128Key} {capacity : Nat}
    (same : PublicInput s t a b h j k l capacity)
    (left : ParentEntry linked s a h k capacity) (right : ParentEntry linked t b j l capacity) :
    guardSites linked (guardEntry linked s) = guardSites linked (guardEntry linked t) := by
  apply guard_sites_public
  rw [(parent_gate left).ticks, (parent_gate right).ticks, same.input]

theorem setup_data_public {s t : CPU} {a b : ByteList} {h j : Header}
    {k l : AES128Key} {capacity : Nat} (same : PublicInput s t a b h j k l capacity) :
    setupTrace s = setupTrace t := by
  have sp : s.reg 2 = t.reg 2 := same.sp
  have hdr : s.reg 10 = t.reg 10 := same.header
  have pkt : s.reg 12 = t.reg 12 := same.packet
  simp only [setupTrace, privateStack, headerCountAddress, packetCountAddress, sp, hdr, pkt]

theorem copy_args_public {linked : LinkedImage} {s t : CPU} {a b : ByteList} {h j : Header}
    {k l : AES128Key} {capacity : Nat}
    (same : PublicInput s t a b h j k l capacity)
    (left : ParentEntry linked s a h k capacity) (right : ParentEntry linked t b j l capacity)
    (enough : 17 ≤ (sealed a.bytes h).size) :
    let ga := guardChecked linked s
    let gb := guardChecked linked t
    (ga.reg 2#5 = gb.reg 2#5 ∧ ga.reg 19#5 = gb.reg 19#5) ∧
    ((copyPreparation linked ga).reg 10#5 = (copyPreparation linked gb).reg 10#5 ∧
     (copyPreparation linked ga).reg 11#5 = (copyPreparation linked gb).reg 11#5) := by
  have g₁ := parent_gate left
  have g₂ := parent_gate right
  have p₁ := copy_prepare_ready left g₁ enough
  have p₂ := copy_prepare_ready right g₂ (same.input ▸ enough)
  have stack : privateStack s = privateStack t := by simp [privateStack, same.sp]
  have target : (sealedBuffer s).base = (sealedBuffer t).base := by
    rw [(stack_geometry s).2.1, (stack_geometry t).2.1, stack]
  have packetReadA : s.mem.read64 (s.reg 12#5 + 8#64) = BitVec.ofNat 64 a.offset := left.packetEncoding.offset
  have packetReadB : t.mem.read64 (t.reg 12#5 + 8#64) = BitVec.ofNat 64 b.offset := right.packetEncoding.offset
  have aadA : s.mem.read64 (s.reg 10#5 + 544#64) = BitVec.ofNat 64 h.associated.size := by
    simpa only [BitVec.add_assoc, show (528#64 + 16#64) = 544#64 from rfl] using left.aadEncoding.count
  have aadB : t.mem.read64 (t.reg 10#5 + 544#64) = BitVec.ofNat 64 j.associated.size := by
    simpa only [BitVec.add_assoc, show (528#64 + 16#64) = 544#64 from rfl] using right.aadEncoding.count
  have source : s.reg 12#5 + s.mem.read64 (s.reg 12#5 + 8#64) + s.mem.read64 (s.reg 10#5 + 544#64) =
      t.reg 12#5 + t.mem.read64 (t.reg 12#5 + 8#64) + t.mem.read64 (t.reg 10#5 + 544#64) := by
    rw [packetReadA, packetReadB, aadA, aadB, same.packet, same.offset, same.associated]
  exact ⟨⟨g₁.sp.trans (stack.trans g₂.sp.symm), g₁.packet.trans (same.packet.trans g₂.packet.symm)⟩,
    p₁.destination.trans ((congrArg (· + 24#64) target).trans p₂.destination.symm),
    p₁.source.trans (source.trans p₂.source.symm)⟩

theorem public_open_registers {linked : LinkedImage} {s t u v : CPU} {a b : ByteList} {h j : Header}
    {k l : AES128Key} {capacity : Nat}
    (same : PublicInput s t a b h j k l capacity)
    (left : OpenRegisters linked s u) (right : OpenRegisters linked t v)
    (r : Reg) (hit : r ∈ ([1#5,2#5,10#5,11#5,12#5,13#5,14#5] : List Reg)) :
    u.reg r = v.reg r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  have stack : privateStack s = privateStack t := by simp [privateStack, same.sp]
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact left.link.trans right.link.symm
  · exact left.sp.trans (stack.trans right.sp.symm)
  · exact left.key.trans (same.key.trans right.key.symm)
  · exact left.nonce.trans ((congrArg (· + 16#64) same.header).trans right.nonce.symm)
  · rw [left.sealed,right.sealed,(stack_geometry s).2.1,(stack_geometry t).2.1,stack]
  · exact left.aad.trans ((congrArg (· + 528#64) same.header).trans right.aad.symm)
  · exact left.message.trans (same.message.trans right.message.symm)

theorem opened_status_public {k l : AES128Key} {iv jv : Crypto.Reference.GcmIv} {a b h j : ByteList}
    {capacity : Nat} (count : a.bytes.size = b.bytes.size)
    (success : (gcmAD k iv a h capacity).1 = 0 ↔ (gcmAD l jv b j capacity).1 = 0) :
    (gcmAD k iv a h capacity).1 = (gcmAD l jv b j capacity).1 := by
  unfold gcmAD at success ⊢
  by_cases short : a.bytes.size < 16
  · simp only [if_pos short, if_pos (count ▸ short)]
  · simp only [if_neg short, if_neg (count ▸ short)] at success ⊢
    by_cases small : capacity < 24 + (a.bytes.size - 16)
    · simp only [if_pos small, if_pos (count ▸ small)]
    · simp only [if_neg small, if_neg (count ▸ small)] at success ⊢
      split_ifs at success ⊢ <;> simp_all

#print axioms guard_paths_public
#print axioms copy_args_public
#print axioms opened_status_public
end Discv5.MessageDecrypt.RISCV64
