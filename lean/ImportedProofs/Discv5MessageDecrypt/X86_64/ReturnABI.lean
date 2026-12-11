import ImportedProofs.Discv5MessageDecrypt.X86_64.ReturnReplay

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256 (regionSlice EncodedByteList)

def restoreOrder : List GPR := [.r15, .r14, .r13, .r12, .rbp, .rbx]

structure Returned (start finish : Cpu) : Prop where
  pc : finish.rip = start.mem.readSize .q start.regs.rsp
  stack : finish.regs.get .rsp = start.regs.get .rsp + 8#64
  live : finish.ms = none
  saved : ∀ r ∈ restoreOrder, finish.regs.get r = start.regs.get r

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
attribute [local irreducible] Mem.readSize Mem.writeSize

private theorem spill_base (s : Cpu) : (saves s).base = s.regs.get .rsp - 48#64 := by
  change s.regs.rsp - 2912#64 + 2864#64 = s.regs.rsp - 48#64
  bv_omega

private theorem saves_words (s : Cpu) :
    ∀ i : Fin 6, (pushSaves s).readSize .q ((saves s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.regs.get (restoreOrder[i.val]!) := by
  have locate (off : Nat) (x : Val) (atOff : x = 48#64 - BitVec.ofNat 64 off) :
      s.regs.get .rsp - x = (saves s).base + BitVec.ofNat 64 off := by
    rw [spill_base, atOff]
    bv_omega
  unfold pushSaves
  dsimp only
  rw [locate 40 8#64 (by decide), locate 32 16#64 (by decide), locate 24 24#64 (by decide),
    locate 16 32#64 (by decide), locate 8 40#64 (by decide), locate 0 48#64 (by decide)]
  let sp := (saves s).base
  let w (m : Mem) (n : Nat) (r : GPR) := m.writeSize .q (sp + BitVec.ofNat 64 n) (s.regs.get r)
  let m1 := w s.mem 40 .rbx
  let m2 := w m1 32 .rbp
  let m3 := w m2 24 .r12
  let m4 := w m3 16 .r13
  let m5 := w m4 8 .r14
  let m6 := w m5 0 .r15
  change ∀ i : Fin 6, m6.readSize .q (sp + BitVec.ofNat 64 (8 * i.val)) = _
  intro i
  fin_cases i
  · change m6.readSize .q (sp + BitVec.ofNat 64 0) = s.regs.get .r15
    rw [show m6 = w m5 0 .r15 from rfl]
    exact read64_write64 ..
  · change m6.readSize .q (sp + BitVec.ofNat 64 8) = s.regs.get .r14
    rw [show m6 = w m5 0 .r15 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m5 sp _ 8 0 (by decide) (by decide) (by decide)]
    rw [show m5 = w m4 8 .r14 from rfl]
    exact read64_write64 ..
  · change m6.readSize .q (sp + BitVec.ofNat 64 16) = s.regs.get .r13
    rw [show m6 = w m5 0 .r15 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m5 sp _ 16 0 (by decide) (by decide) (by decide)]
    rw [show m5 = w m4 8 .r14 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m4 sp _ 16 8 (by decide) (by decide) (by decide)]
    rw [show m4 = w m3 16 .r13 from rfl]
    exact read64_write64 ..
  · change m6.readSize .q (sp + BitVec.ofNat 64 24) = s.regs.get .r12
    rw [show m6 = w m5 0 .r15 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m5 sp _ 24 0 (by decide) (by decide) (by decide)]
    rw [show m5 = w m4 8 .r14 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m4 sp _ 24 8 (by decide) (by decide) (by decide)]
    rw [show m4 = w m3 16 .r13 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m3 sp _ 24 16 (by decide) (by decide) (by decide)]
    rw [show m3 = w m2 24 .r12 from rfl]
    exact read64_write64 ..
  · change m6.readSize .q (sp + BitVec.ofNat 64 32) = s.regs.get .rbp
    rw [show m6 = w m5 0 .r15 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m5 sp _ 32 0 (by decide) (by decide) (by decide)]
    rw [show m5 = w m4 8 .r14 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m4 sp _ 32 8 (by decide) (by decide) (by decide)]
    rw [show m4 = w m3 16 .r13 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m3 sp _ 32 16 (by decide) (by decide) (by decide)]
    rw [show m3 = w m2 24 .r12 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m2 sp _ 32 24 (by decide) (by decide) (by decide)]
    rw [show m2 = w m1 32 .rbp from rfl]
    exact read64_write64 ..
  · change m6.readSize .q (sp + BitVec.ofNat 64 40) = s.regs.get .rbx
    rw [show m6 = w m5 0 .r15 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m5 sp _ 40 0 (by decide) (by decide) (by decide)]
    rw [show m5 = w m4 8 .r14 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m4 sp _ 40 8 (by decide) (by decide) (by decide)]
    rw [show m4 = w m3 16 .r13 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m3 sp _ 40 16 (by decide) (by decide) (by decide)]
    rw [show m3 = w m2 24 .r12 from rfl]
    dsimp only [w]
    rw [write64_keeps_word m2 sp _ 40 24 (by decide) (by decide) (by decide)]
    rw [show m2 = w m1 32 .rbp from rfl]
    dsimp only [w]
    rw [write64_keeps_word m1 sp _ 40 32 (by decide) (by decide) (by decide)]
    rw [show m1 = w s.mem 40 .rbx from rfl]
    exact read64_write64 ..

theorem restore_abi {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s initial : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    (pc : initial.rip = base + 143#64) (live : initial.ms = none) (sp : initial.regs.get .rsp = privateStack s)
    (saved : ∀ p, (saves s).Contains p → initial.mem.read p = (pushSaves s).read p)
    (link : initial.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp)
    (resident : Crypto.X86_64.FieldReplay.loaded (chunks wc wg) base initial) :
    ∃ events out, LinkedReplay (wrapperFamily base wc wg) a initial events out ∧
      Returned s out ∧ out.mem = initial.mem ∧ out.regs.get .rax = initial.regs.get .rax ∧
      events = restoreTrace (base + 143#64) (privateStack s) := by
  have saveAccess : Crypto.AES128GCMAE.X86_64.ReadRegion a (saves s) :=
    read_slice h.stackAccess.toReadRegion 2864 48 (show 2912 ≤ 2912 by decide)
  obtain ⟨events, path⟩ := restore_path h.codeRights saveAccess h.returnAccess pc live sp
  let work := executeLinear restore initial
  obtain ⟨_, stillLive, mem, stack, status, r15, r14, r13, r12, rbp, rbx⟩ :=
    restore_state initial live
  have cleaned : work.regs.get .rsp = s.regs.rsp := by
    rw [stack, sp, privateStack, BitVec.sub_add_cancel]
    rfl
  have returnAddr : work.mem.readSize .q (work.regs.get .rsp) = s.mem.readSize .q s.regs.rsp := by
    rw [mem, cleaned, link]
  have ret := step_return work stillLive (returnAddr.symm ▸ h.returnCanonical)
  have saveBase : initial.regs.get .rsp + 1320#64 = (saves s).base := by
    rw [sp, spill_base, privateStack]
    bv_omega
  have word (i : Fin 6) :
      initial.mem.readSize .q ((saves s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.regs.get (restoreOrder[i.val]!) := by
    refine (span_read64 (r := saves s) ?_ saveAccess.valid saved).trans (saves_words s i)
    change 8 * i.val + 8 ≤ 48
    have := i.isLt
    omega
  refine ⟨events, step returnInst work, path.replay h.codeRights resident, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [ret]
    exact returnAddr
  · rw [ret]
    simp [cleaned]
    rfl
  · rw [ret]
    exact stillLive
  · intro r member
    rw [ret]
    simp only [restoreOrder, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · change work.regs.get .r15 = _
      rw [r15, saveBase]
      have first : initial.mem.readSize .q ((saves s).base + 0#64) = s.regs.get .r15 := word 0
      rwa [BitVec.add_zero] at first
    · change work.regs.get .r14 = _
      rw [r14, saveBase]
      exact word 1
    · change work.regs.get .r13 = _
      rw [r13, saveBase]
      exact word 2
    · change work.regs.get .r12 = _
      rw [r12, saveBase]
      exact word 3
    · change work.regs.get .rbp = _
      rw [rbp, saveBase]
      exact word 4
    · change work.regs.get .rbx = _
      rw [rbx, saveBase]
      exact word 5
  · rw [ret]
    exact mem
  · rw [ret]
    exact status
  · rw [path.trace, restore_trace initial live, pc, show initial.regs.rsp = privateStack s from sp]

end Discv5.MessageDecrypt.X86_64
