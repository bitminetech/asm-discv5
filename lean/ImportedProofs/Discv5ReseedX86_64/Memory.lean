import ImportedProofs.Discv5ReseedX86_64.Setup

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

attribute [local irreducible] Mem.readSize Mem.writeSize

def locals (s : Cpu) : Val := s.regs.get .rsp - 152#64
def stateKey (s : Cpu) : Val := s.regs.get .rdi + 112#64

def savedMemory (s : Cpu) : Mem :=
  let sp := locals s
  let m := s.mem.writeSize .q (sp + 144#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp + 136#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp + 128#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp + 120#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp + 112#64) (s.regs.get .r14)
  m.writeSize .q (sp + 104#64) (s.regs.get .r15)

def withHeader (s : Cpu) : Mem :=
  let sp := locals s
  let m := (savedMemory s).writeSize .q sp 88#64
  let m := m.writeSize .q (sp + 8#64) 24#64
  m.writeSize .q (sp + 16#64) 64#64

def withPayload (s : Cpu) : Mem :=
  let sp := locals s
  let k := stateKey s
  let e := s.regs.get .rsi
  let m := withHeader s
  let m := m.writeSize .q (sp + 24#64) (m.readSize .q k)
  let m := m.writeSize .q (sp + 32#64) (m.readSize .q (k + 8#64))
  let m := m.writeSize .q (sp + 40#64) (m.readSize .q (k + 16#64))
  let m := m.writeSize .q (sp + 48#64) (m.readSize .q (k + 24#64))
  let m := m.writeSize .q (sp + 56#64) (m.readSize .q e)
  let m := m.writeSize .q (sp + 64#64) (m.readSize .q (e + 8#64))
  let m := m.writeSize .q (sp + 72#64) (m.readSize .q (e + 16#64))
  m.writeSize .q (sp + 80#64) (m.readSize .q (e + 24#64))

theorem setup_memory (s : Cpu) (live : s.ms = none) :
    (setup s).mem = withPayload s := by
  simp [setup, setupInstructions, save_step, allocate_step, move_step,
    header_step, load_step, store_step, lea_step, live, withPayload, withHeader,
    locals, stateKey, savedMemory, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    Regs.get_set_ne]

theorem local_write_outside (m : Mem) (base p value : Val) (offset : Nat)
    (bound : offset + 8 ≤ 152) (outside : 152 ≤ (p - base).toNat) :
    (m.writeSize .q (base + BitVec.ofNat 64 offset) value).read p = m.read p := by
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro byte collision
  rw [collision, BitVec.add_assoc, ← BitVec.ofNat_add,
    Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
  omega

theorem local_write_zero_outside (m : Mem) (base p value : Val)
    (outside : 152 ≤ (p - base).toNat) :
    (m.writeSize .q base value).read p = m.read p := by
  simpa using local_write_outside m base p value 0 (by decide) outside

theorem payload_outside (s : Cpu) (p : Val) (outside : 152 ≤ (p - locals s).toNat) :
    (withPayload s).read p = s.mem.read p := by
  unfold withPayload withHeader savedMemory
  dsimp only
  repeat' first |
    rw [local_write_zero_outside _ _ _ _ outside] |
    rw [local_write_outside (offset := 8) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 16) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 24) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 32) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 40) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 48) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 56) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 64) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 72) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 80) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 104) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 112) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 120) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 128) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 136) _ _ _ _ (by decide) outside] |
    rw [local_write_outside (offset := 144) _ _ _ _ (by decide) outside]

theorem read_word_congr (m m' : Mem) (address : Val)
    (same : ∀ j < 8, m.read (address + BitVec.ofNat 64 j) = m'.read (address + BitVec.ofNat 64 j)) :
    m.readSize .q address = m'.readSize .q address := by
  simpa only [Mem.readSize, Size.bytes] using Mem.readN_congr m m' address 8 same

theorem read_word_after_local_write (m : Mem) (base address value : Val) (offset : Nat)
    (bound : offset + 8 ≤ 152)
    (outside : ∀ j < 8, 152 ≤ (address + BitVec.ofNat 64 j - base).toNat) :
    (m.writeSize .q (base + BitVec.ofNat 64 offset) value).readSize .q address =
      m.readSize .q address := by
  apply read_word_congr
  intro j hj
  exact local_write_outside m base _ value offset bound (outside j hj)

theorem read_word_after_distinct_word (m : Mem) (base value : Val) (rd wr : Nat)
    (rdBound : rd + 8 ≤ 152) (wrBound : wr + 8 ≤ 152)
    (distinct : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) :
    (m.writeSize .q (base + BitVec.ofNat 64 wr) value).readSize
       .q (base + BitVec.ofNat 64 rd) = m.readSize .q (base + BitVec.ofNat 64 rd) := by
  apply read_word_congr
  intro j hj
  rw [← byteView_read, byteView_write64]
  apply Crypto.ARM64.Imported.read8_write64_outside_ne
  intro b bad
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at bad
  have a := congrArg (fun point => (point - base).toNat) bad
  change (base + BitVec.ofNat 64 (rd + j) - base).toNat =
    (base + BitVec.ofNat 64 (wr + b.val) - base).toNat at a
  simp only [Crypto.ARM64.Imported.address_delta] at a
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rd+j < 2^64 by omega),
    Nat.mod_eq_of_lt (show wr+b.val < 2^64 by have := b.isLt; omega)] at a
  have := b.isLt
  omega

def stagedMemory (s : Cpu) : Mem :=
  let sp := locals s
  let k := stateKey s
  let e := s.regs.get .rsi
  let original := s.mem
  let m := withHeader s
  let m := m.writeSize .q (sp + 24#64) (original.readSize .q k)
  let m := m.writeSize .q (sp + 32#64) (original.readSize .q (k + 8#64))
  let m := m.writeSize .q (sp + 40#64) (original.readSize .q (k + 16#64))
  let m := m.writeSize .q (sp + 48#64) (original.readSize .q (k + 24#64))
  let m := m.writeSize .q (sp + 56#64) (original.readSize .q e)
  let m := m.writeSize .q (sp + 64#64) (original.readSize .q (e + 8#64))
  let m := m.writeSize .q (sp + 72#64) (original.readSize .q (e + 16#64))
  m.writeSize .q (sp + 80#64) (original.readSize .q (e + 24#64))

def SourceOutside (s : Cpu) : Prop :=
  ∀ i < 32,
    152 ≤ (stateKey s + BitVec.ofNat 64 i - locals s).toNat ∧
    152 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - locals s).toNat

private theorem read_word_after_local_write_zero (m : Mem) (base address value : Val)
    (outside : ∀ j < 8, 152 ≤ (address + BitVec.ofNat 64 j - base).toNat) :
    (m.writeSize .q base value).readSize .q address = m.readSize .q address := by
  simpa using read_word_after_local_write m base address value 0 (by decide) outside

private theorem source_word_outside (s : Cpu) (outside : SourceOutside s)
    (off : Nat) (bound : off ≤ 24) :
    (∀ j < 8, 152 ≤ (stateKey s + BitVec.ofNat 64 off + BitVec.ofNat 64 j - locals s).toNat) ∧
    (∀ j < 8, 152 ≤ (s.regs.get .rsi + BitVec.ofNat 64 off + BitVec.ofNat 64 j - locals s).toNat) := by
  constructor <;> intro j jBound <;> rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · exact (outside (off + j) (by omega)).1
  · exact (outside (off + j) (by omega)).2

def sites (s : Cpu) : List (Nat × Val) :=
  [(24, stateKey s), (32, stateKey s + 8#64), (40, stateKey s + 16#64), (48, stateKey s + 24#64),
   (56, s.regs.get .rsi), (64, s.regs.get .rsi + 8#64), (72, s.regs.get .rsi + 16#64),
   (80, s.regs.get .rsi + 24#64)]

def copySlots (base : Val) (initial : Option Mem) (m : Mem) : List (Nat × Val) → Mem
  | [] => m
  | (offset, source) :: tail =>
    let word := (initial.getD m).readSize .q source
    copySlots base initial (m.writeSize .q (base + BitVec.ofNat 64 offset) word) tail

theorem header_outside (s : Cpu) (p : Val) (outside : 152 ≤ (p - locals s).toNat) :
    (withHeader s).read p = s.mem.read p := by
  unfold withHeader savedMemory
  dsimp only
  rw [local_write_outside (offset := 16) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 8) _ _ _ _ (by decide) outside,
    local_write_zero_outside _ _ _ _ outside,
    local_write_outside (offset := 104) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 112) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 120) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 128) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 136) _ _ _ _ (by decide) outside,
    local_write_outside (offset := 144) _ _ _ _ (by decide) outside]

theorem copy_stage (base : Val) (original m : Mem) (slots : List (Nat × Val))
    (outside : ∀ p, 152 ≤ (p - base).toNat → m.read p = original.read p)
    (ready : ∀ site ∈ slots, site.1 + 8 ≤ 152 ∧
      ∀ j < 8, 152 ≤ (site.2 + BitVec.ofNat 64 j - base).toNat) :
    copySlots base none m slots = copySlots base (some original) m slots := by
  induction slots generalizing m with
  | nil => rfl
  | cons site tail ih =>
    obtain ⟨offset, source⟩ := site
    have ⟨bound, stable⟩ := ready (offset, source) (by simp)
    have read : m.readSize .q source = original.readSize .q source :=
      read_word_congr _ _ _ (fun j hj => outside _ (stable j hj))
    simp only [copySlots, Option.getD_none, Option.getD_some, read]
    apply ih
    · intro p hp
      rw [local_write_outside _ _ _ _ _ bound hp]
      exact outside p hp
    · exact fun site member => ready site (List.mem_cons_of_mem _ member)

theorem payload_original (s : Cpu) (outside : SourceOutside s) :
    withPayload s = stagedMemory s := by
  change copySlots (locals s) none (withHeader s) (sites s) =
    copySlots (locals s) (some s.mem) (withHeader s) (sites s)
  apply copy_stage
  · exact header_outside s
  · have k0 : ∀ j < 8, 152 ≤ (stateKey s + BitVec.ofNat 64 j - locals s).toNat :=
      fun j hj => (outside j (by omega)).1
    have e0 : ∀ j < 8, 152 ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - locals s).toNat :=
      fun j hj => (outside j (by omega)).2
    have ⟨k8, e8⟩ := source_word_outside s outside 8 (by decide)
    have ⟨k16, e16⟩ := source_word_outside s outside 16 (by decide)
    have ⟨k24, e24⟩ := source_word_outside s outside 24 (by decide)
    intro site member
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, k0⟩
    · exact ⟨by simp, k8⟩
    · exact ⟨by simp, k16⟩
    · exact ⟨by simp, k24⟩
    · exact ⟨by simp, e0⟩
    · exact ⟨by simp, e8⟩
    · exact ⟨by simp, e16⟩
    · exact ⟨by simp, e24⟩

end Discv5.Reseed.X86_64
