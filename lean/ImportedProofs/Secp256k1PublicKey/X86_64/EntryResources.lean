import ImportedProofs.Secp256k1PublicKey.X86_64.OutcomePair
import Proofs.KzgFrMul.X86Access

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnSlots popInstruction releaseFrame release_step
  savedBase frame_saved_outside frame_saved_word)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction push_grants restore_grants)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrFromDigest (digestWords decodeWord)
open Crypto.P256.ModAdd (Words)

def linkArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def savedArea (s : Cpu) : Region := ⟨savedBase s, 48⟩
def scalarArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def orderArea (base : Val) : Region := ⟨base + 0x2510#64, 32⟩

def Readable (a : Authority) (r : Region) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ a.readable p

def Writable (a : Authority) (r : Region) : Prop :=
  ∀ p, r.Contains p → canonical p = true ∧ a.writable p

structure EntryResources (base : Val) (s : Cpu) (a : Authority) : Prop where
  pc : s.rip = base
  live : s.ms = none
  image : loaded instructions base s
  code : CodeAuthority instructions base a
  rejectCanonical : canonical (base + 0x186#64) = true
  linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  savedValid : (savedArea s).Valid
  scalarValid : (scalarArea s).Valid
  orderValid : (orderArea base).Valid
  linkValid : (linkArea s).Valid
  savedRead : Readable a (savedArea s)
  savedWrite : Writable a (savedArea s)
  scalarRead : Readable a (scalarArea s)
  orderRead : Readable a (orderArea base)
  linkRead : Readable a (linkArea s)
  scalarAway : (savedArea s).Disjoint (scalarArea s)
  orderAway : (savedArea s).Disjoint (orderArea base)
  linkAway : (savedArea s).Disjoint (linkArea s)
  orderValue : (modulusWordsAt { s with regs := s.regs.set .rdx (orderArea base).base }).value = order

theorem blockRead {a : Authority} {r : Region} (valid : r.Valid) (read : Readable a r)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : DataPermitted a ⟨false, r.base + BitVec.ofNat 64 off, 8⟩ := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := hp
  apply read
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change i < 8 at hi; omega)

theorem blockWrite {a : Authority} {r : Region} (valid : r.Valid) (write : Writable a r)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : DataPermitted a ⟨true, r.base + BitVec.ofNat 64 off, 8⟩ := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := hp
  apply write
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change i < 8 at hi; omega)

theorem exit_grants {base : Val} {s u : Cpu} {a : Authority} (h : EntryResources base s a)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 344#64) (live : u.ms = none) :
    DataGrants a leave u := by
  have stack : (releaseFrame u 296 7).regs.get .rsp = savedBase s + BitVec.ofNat 64 0 := by
    simp only [releaseFrame, Regs.get_set_same, sp, savedBase]
    bv_omega
  have safe : ∀ r ∈ returnSlots, r.1 ≠ .rsp := by decide
  have grants := restore_grants (authority := a) returnSlots (savedBase s) 0 (releaseFrame u 296 7)
    live stack safe (by decide)
  change DataGrants a (⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ :: returnSlots.map popInstruction ++
    [⟨.ret, 1⟩]) u
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply grants
  intro off _ align fit
  have span : off + 8 ≤ 56 := fit
  by_cases within : off + 8 ≤ 48
  · exact blockRead h.savedValid h.savedRead off within
  · have last : off = 48 := by omega
    subst off
    have address : savedBase s + BitVec.ofNat 64 48 = (linkArea s).base + BitVec.ofNat 64 0 := by
      unfold savedBase linkArea
      bv_omega
    rw [address]
    exact blockRead h.linkValid h.linkRead 0 (by change 8 ≤ 8; decide)

set_option maxHeartbeats 9000000 in
theorem saved_word_kept {s : Cpu} {r : Region} (savedValid : (savedArea s).Valid) (valid : r.Valid)
    (apart : (savedArea s).Disjoint r) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    (saveState s).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  have ins : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change i < 8 at hi; omega)
  apply frame_saved_outside .finish
  apply Crypto.ARM64.Imported.caller_outside_delta (savedArea s) savedValid
  exact fun hit => apart _ ⟨hit, ins⟩

private theorem no_mem (a : Authority) (s : Cpu) (i : Instr)
    (h : Crypto.Poly1305.X86_64.localAccesses s i = some []) : DataGrants a [i] s :=
  ⟨⟨[], h, by simp⟩, trivial⟩

private theorem scalar_word_grant {a : Authority} {s : Cpu} (r : GPR) (off : Val) (len : Nat)
    (h : DataPermitted a ⟨false, s.regs.get .rbx + off, 8⟩) : DataGrants a (readWord r off len) s := by
  let access : DataAccess := ⟨false, s.regs.get .rbx + off, 8⟩
  have first : Crypto.Poly1305.X86_64.localAccesses s
      ⟨.mov .q (.reg r) (.mem (Crypto.ChaCha20.X86_64.fromReg .rbx off)), len⟩ = some [access] :=
    Crypto.Poly1305.X86_64.load_word_accesses s r .rbx off len
  refine ⟨⟨[access], first, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  intro b listed
  rw [List.mem_singleton.mp listed]
  exact h

private theorem compare_word_grant {a : Authority} {s : Cpu} (carry : Bool) (r : GPR) (off : Val)
    (live : s.ms = none) (h : DataPermitted a ⟨false, s.regs.get .rdx + off, 8⟩) :
    DataGrants a (compareWord carry r off) s := by
  let u := step ⟨.mov .q (.reg .rax) (.reg r), 3⟩ s
  have same : u.regs.get .rdx = s.regs.get .rdx := by
    unfold u
    rw [Crypto.P256.PointLoad.X86_64.copy_input _ _ live]
    simp [Crypto.P256.PointLoad.X86_64.copyInput, Regs.get_set_ne]
  let access : DataAccess := ⟨false, s.regs.get .rdx + off, 8⟩
  have first (kind : BinKind) (len : Nat) (arith : kind = .sub ∨ kind = .sbb) :
      Crypto.Poly1305.X86_64.localAccesses u
        ⟨.bin kind .q (.reg .rax) (.mem (Crypto.ChaCha20.X86_64.fromReg .rdx off)), len⟩ = some [access] := by
    rcases arith with rfl | rfl <;>
      simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg,
        Ea.addr, Ea.offset, same, access]
  have allowed : ∀ b ∈ [access], DataPermitted a b := by
    intro b listed
    rw [List.mem_singleton.mp listed]
    exact h
  cases carry
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[access], first .sub 3 (Or.inl rfl), allowed⟩, trivial⟩⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[access], first .sbb 4 (Or.inr rfl), allowed⟩, trivial⟩⟩

set_option maxHeartbeats 5000000 in
private theorem scalar_grants {base : Val} {s : Cpu} {a : Authority} (entry : EntryResources base s a)
    (opened : Entered s (entered s)) :
    DataGrants a readScalar (entered s) := by
  let a0 := entered s
  let a1 := loadedWord a0 .r11 0 3
  let a2 := loadedWord a1 .r10 8 4
  let a3 := loadedWord a2 .r9 16 4
  have a0Live : a0.ms = none := opened.live.trans entry.live
  have input0 : a0.regs.get .rbx = s.regs.get .rdi := opened.scalar
  have input1 : a1.regs.get .rbx = s.regs.get .rdi := by simp [a1, loadedWord, Regs.get_set_ne, input0]
  have input2 : a2.regs.get .rbx = s.regs.get .rdi := by simp [a2, loadedWord, Regs.get_set_ne, input1]
  have input3 : a3.regs.get .rbx = s.regs.get .rdi := by simp [a3, loadedWord, Regs.get_set_ne, input2]
  have grant (u : Cpu) (same : u.regs.get .rbx = s.regs.get .rdi) (off : Nat) (fit : off + 8 ≤ 32) :
      DataPermitted a ⟨false, u.regs.get .rbx + BitVec.ofNat 64 off, 8⟩ := by
    rw [same]
    exact blockRead entry.scalarValid entry.scalarRead off fit
  have step1 : execute (readWord .r11 0 3) a0 = a1 := read_word _ _ _ _ a0Live
  have step2 : execute (readWord .r10 8 4) a1 = a2 := read_word _ _ _ _ a0Live
  have step3 : execute (readWord .r9 16 4) a2 = a3 := read_word _ _ _ _ a0Live
  change DataGrants a readScalar a0
  simp only [readScalar, data_grants_append, Crypto.Poly1305.X86_64.execute_append, step1, step2, step3]
  exact ⟨⟨⟨scalar_word_grant .r11 0 3 (grant a0 input0 0 (by decide)),
    scalar_word_grant .r10 8 4 (grant a1 input1 8 (by decide))⟩,
    scalar_word_grant .r9 16 4 (grant a2 input2 16 (by decide))⟩,
    scalar_word_grant .r8 24 4 (grant a3 input3 24 (by decide))⟩

private theorem compare_grants {base : Val} {s : Cpu} {a : Authority} (entry : EntryResources base s a)
    (u : Cpu) (live : u.ms = none) (pool : u.regs.get .rdx = (orderArea base).base) :
    DataGrants a compareModulus u := by
  let u1 := execute (compareWord false .r8 0) u
  let u2 := execute (compareWord true .r9 8) u1
  let u3 := execute (compareWord true .r10 16) u2
  have a0 := word_compare false .r8 0 u live
  have a1 := word_compare true .r9 8 u1 a0.live
  have a2 := word_compare true .r10 16 u2 a1.live
  have p1 : u1.regs.get .rdx = (orderArea base).base := (a0.saved .rdx (by decide)).trans pool
  have p2 : u2.regs.get .rdx = (orderArea base).base := (a1.saved .rdx (by decide)).trans p1
  have p3 : u3.regs.get .rdx = (orderArea base).base := (a2.saved .rdx (by decide)).trans p2
  have grant (v : Cpu) (hp : v.regs.get .rdx = (orderArea base).base) (off : Nat) (fit : off + 8 ≤ 32) :
      DataPermitted a ⟨false, v.regs.get .rdx + BitVec.ofNat 64 off, 8⟩ := by
    rw [hp]
    exact blockRead entry.orderValid entry.orderRead off fit
  simp only [compareModulus, data_grants_append, Crypto.Poly1305.X86_64.execute_append]
  exact ⟨⟨⟨compare_word_grant false .r8 0 live (grant u pool 0 (by decide)),
    compare_word_grant true .r9 8 a0.live (grant u1 p1 8 (by decide))⟩,
    compare_word_grant true .r10 16 a1.live (grant u2 p2 16 (by decide))⟩,
    compare_word_grant true .r11 24 a2.live (grant u3 p3 24 (by decide))⟩

set_option maxRecDepth 13000 in
set_option maxHeartbeats 8000000 in
theorem EntryResources.dispatch {base : Val} {s : Cpu} {a : Authority} (h : EntryResources base s a) :
    DispatchAdmission base s a := by
  have opened := enter_effect s h.live
  have read := read_scalar (entered s) (opened.live.trans h.live)
  have order := order_address (readKey s) (read.live.trans (opened.live.trans h.live))
  have pool : (atCompare s).regs.get .rdx = (orderArea base).base := by
    change (step orderAddress (readKey s)).regs.get .rdx = _
    rw [order.table, show (readKey s).rip = _ from read.pc, show (entered s).rip = _ from opened.pc, h.pc]
    simp [orderArea, BitVec.add_assoc]
  have acquire : DataGrants a enter s := by
    have sp : s.regs.get .rsp = savedBase s + BitVec.ofNat 64 (8 * saveSlots.length) := by
      change s.regs.get .rsp = s.regs.get .rsp - 48#64 + 48#64
      rw [BitVec.sub_add_cancel]
    have pushed := push_grants (authority := a) saveSlots (savedBase s) s h.live sp
      (fun off fit => blockWrite h.savedValid h.savedWrite off fit)
    rw [enter, data_grants_append]
    refine ⟨pushed, ?_⟩
    repeat' first
      | apply And.intro
      | exact ⟨[], rfl, by simp⟩
      | exact trivial
  have full : DataGrants a dispatchCode s := by
    simp only [dispatchCode, data_grants_append, Crypto.Poly1305.X86_64.execute_append]
    exact ⟨⟨⟨⟨acquire, scalar_grants h opened⟩, no_mem a _ orderAddress rfl⟩,
      compare_grants h (atCompare s) (order.live.trans (read.live.trans (opened.live.trans h.live))) pool⟩,
      gate_has_no_data _ _⟩
  have mem : (atCompare s).mem = (saveState s).mem := order.memory.trans (read.mem.trans opened.memory)
  refine ⟨h.pc, h.live, h.image, h.code, full, h.rejectCanonical, ?_, ?_⟩
  · simp only [modulusWordsAt, pool, mem]
    have low := saved_word_kept h.savedValid h.orderValid h.orderAway 0 (by change 8 ≤ 32; decide)
    simp only [BitVec.add_zero] at low
    rw [low,
      saved_word_kept h.savedValid h.orderValid h.orderAway 8 (by change 16 ≤ 32; decide),
      saved_word_kept h.savedValid h.orderValid h.orderAway 16 (by change 24 ≤ 32; decide),
      saved_word_kept h.savedValid h.orderValid h.orderAway 24 (by change 32 ≤ 32; decide)]
    simpa only [modulusWordsAt, Regs.get_set_same, BitVec.add_zero] using h.orderValue
  · rw [show (entered s).mem = _ from opened.memory]
    have word (i : Nat) (fit : i + 8 ≤ 32) :
        decodeWord (byteView (saveState s).mem) (s.regs.get .rdi + BitVec.ofNat 64 i) =
          decodeWord (byteView s.mem) (s.regs.get .rdi + BitVec.ofNat 64 i) := by
      simp only [← Crypto.Kzg.FrFromDigest.reverse_load_word, ← byteView_read64]
      exact congrArg Arm64.rev64 (saved_word_kept h.savedValid h.scalarValid h.scalarAway i fit)
    simp only [digestWords, word 24 (by decide), word 16 (by decide), word 8 (by decide),
      show decodeWord (byteView (saveState s).mem) (s.regs.get .rdi) = decodeWord (byteView s.mem)
        (s.regs.get .rdi) by simpa only [BitVec.add_zero] using word 0 (by decide)]

theorem EntryResources.rejection {base : Val} {s : Cpu} {a : Authority} (h : EntryResources base s a) :
    RejectionAdmission base s a := by
  obtain ⟨_, _, d⟩ := dispatch_replay_traced h.dispatch
  exact ⟨h.dispatch, exit_grants h d.stack d.live, h.linkCanonical,
    by simpa only [linkArea, BitVec.add_zero] using
      saved_word_kept h.savedValid h.linkValid h.linkAway 0 (by change 8 ≤ 8; decide)⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
