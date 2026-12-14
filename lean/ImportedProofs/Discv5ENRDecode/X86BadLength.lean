import ImportedProofs.Discv5ENRDecode.X86ZeroFrame
import ImportedProofs.Discv5ENRDecode.X86LengthRun
import ImportedProofs.Discv5ENRDecode.Reference

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

theorem reference_length {size : Nat} {wire : ByteArray} (enough : 10240 ≤ size)
    (length : wire.size = 0 ∨ 300 < wire.size) : reference size wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  have error : ∃ why, EthLib.Networking.Enr.decode wire = .error why := by
    rcases length with empty | tooBig
    · have noInput : wire = ByteArray.empty := by
        apply ByteArray.ext
        apply Array.ext
        · exact empty
        · intro i hi _
          change i < wire.size at hi
          omega
      subst wire
      exact ⟨_, rfl⟩
    · unfold EthLib.Networking.Enr.decode
      have over : EthLib.Networking.Enr.MAX_RECORD_SIZE < wire.size := tooBig
      rw [if_pos over]
      exact ⟨_, rfl⟩
  obtain ⟨why, failure⟩ := error
  rw [failure]
  rfl

def countAddress (s : Cpu) := s.regs.get .rdi + 16#64

/-- Access to the ByteList count is needed only after the capacity check.
    Entry size is tied to the independently accessible input allocation. -/
structure CountRights (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu)
    (wire : ByteArray) : Prop extends ClearRights base layout a s where
  window : (savedWindow s).Valid
  separateOutput : (savedWindow s).Disjoint (clearOutput s)
  separateLink : (savedWindow s).Disjoint (clearLink s)
  count : (s.mem.readSize .q (countAddress s)).toNat = wire.size
  readable : DataPermitted a ⟨false, countAddress s, 8⟩
  outside : ∀ i < 8, let p := countAddress s + BitVec.ofNat 64 i
    ¬(clearOutput s).Contains p ∧ ¬(clearLink s).Contains p ∧ 48 ≤ (p - savedBase s).toNat

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}

theorem CountRights.after_clear (h : CountRights base layout a s wire)
    (run : Cleared base layout a s t events) : (wireCount t).toNat = wire.size := by
  rw [wireCount, run.input, ← h.count]
  apply congrArg BitVec.toNat
  apply Mem.readN_congr
  intro i inside
  obtain ⟨out, link, save⟩ := h.outside i inside
  exact run.initial h.toClearRights _ out link save

theorem CountRights.checked (h : CountRights base layout a s wire)
    (run : Cleared base layout a s t events) :
    LinkedReplay (family base layout) a t (lengthTrace t) (lengthState t) ∧
    Frame s (lengthState t) ∧
    (lengthState t).rip = if wire.size = 0 ∨ 300 < wire.size then base + 1158#64 else base + 80#64 := by
  have read : DataPermitted a ⟨false, t.regs.get .rbx + 16#64, 8⟩ := by
    rw [run.input]; exact h.readable
  refine ⟨length_replay run.pc run.live (run.image h.toClearRights) h.code read,
    (run.frame h.toClearRights h.window h.separateOutput h.separateLink).length, ?_⟩
  have empty : wireCount t = 0 ↔ wire.size = 0 := by
    rw [← BitVec.toNat_inj, h.after_clear run]; rfl
  simp only [length_pc run.pc, empty, h.after_clear run]

def lengthEvents (base : Val) (s : Cpu) (size : Nat) :=
  let first := blockEvents base .at55 {rbx := s.regs.rdi}
  if size = 0 then first else first ++ blockEvents base .at68 {}

theorem CountRights.length_events (h : CountRights base layout a s wire)
    (run : Cleared base layout a s t events) : lengthTrace t = lengthEvents base s wire.size := by
  have firstEq : parentTrace Block.at55.ops t = blockEvents base .at55 {rbx := s.regs.rdi} :=
    trace55 run.live rfl run.pc run.input
  have empty : wireCount t = 0 ↔ wire.size = 0 := by
    rw [← BitVec.toNat_inj, h.after_clear run]; rfl
  simp only [lengthTrace, lengthEvents, empty, firstEq]
  split
  · rfl
  next pos =>
    have pc : (zeroChecked t).rip = base + 68#64 := by
      simp only [zeroChecked, if_neg (mt empty.mp pos), run.pc, BitVec.add_assoc]; rfl
    exact congrArg _ (show parentTrace Block.at68.ops (zeroChecked t) = blockEvents base .at68 {} from
      trace68 run.live rfl pc)

theorem CountRights.reject_length (h : CountRights base layout a s wire)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat)
    (length : wire.size = 0 ∨ 300 < wire.size) :
    reference (s.mem.readSize .q (s.regs.get .rsi)).toNat wire = .invalidRecord ∧
    ∃ cleared trace seen out, Cleared base layout a s cleared trace ∧
      Limited 40 (family base layout) a cleared seen out ∧
      seen = lengthEvents base s wire.size ++ rejectEvents base s ∧
      Returned s (badRecord (lengthState cleared)) out ∧ out.regs.get .rax = 4 ∧
      out.mem = cleared.mem := by
  obtain ⟨t, trace, run⟩ := h.toClearRights.clear fits
  obtain ⟨checked, frame, pc⟩ := h.checked run
  rw [if_pos length] at pc
  have image := checked.keeps_code ⟨h.code.code, h.code.separate⟩ (run.image h.toClearRights)
  obtain ⟨seen, out, ⟨replay, tailBound⟩, tailEq, returned, status, same⟩ := h.toEntryRights.reject pc frame image
  have memory : (lengthState t).mem = t.mem := by unfold lengthState; split <;> rfl
  exact ⟨reference_length fits length, t, trace, _, out, run, ⟨checked.append replay, by
    unfold lengthTrace
    dsimp only
    split <;> count_steps⟩, by rw [h.length_events run, tailEq], returned, status,
    same.trans memory⟩

end Discv5.ENRDecode.X86_64
