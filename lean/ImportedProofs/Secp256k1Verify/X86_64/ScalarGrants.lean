import ImportedProofs.Secp256k1Verify.X86_64.SignatureCompare
import ImportedProofs.Secp256k1Verify.X86_64.Admission

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append localAccesses loadWord load_word_effect)
open Crypto.X86_64 (DataByte)
open Crypto.P256.ModPow.X86_64 (Readable checked_access)

set_option maxRecDepth 13000
set_option maxHeartbeats 4500000

private def wordRead (p : Val) : DataAccess := ⟨false, p, 8⟩

private theorem load_word_allowed (a : Authority) (s : Cpu) (dst base : GPR) (off : Val) (width : Nat)
    (grant : ∀ p, DataByte (wordRead (s.regs.get base + off)) p → canonical p = true ∧ a.readable p) :
    DataGrants a [loadWord dst base off width] s := by
  refine ⟨⟨[wordRead (s.regs.get base + off)], ?_, ?_⟩, trivial⟩
  · simp [localAccesses, loadWord, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, wordRead, fromReg, Ea.addr, Ea.offset]
  · intro event picked p hit
    simp only [List.mem_singleton] at picked
    subst event
    exact grant p hit

private theorem byte_swap_allowed (a : Authority) (s : Cpu) (r : GPR) :
    DataGrants a [⟨.bswap .q r, 3⟩] s :=
  ⟨⟨[], rfl, by simp⟩, trivial⟩

private theorem load_swap_allowed (a : Authority) (s : Cpu) (dst base : GPR) (off : Val) (width : Nat)
    (grant : ∀ p, DataByte (wordRead (s.regs.get base + off)) p → canonical p = true ∧ a.readable p) :
    DataGrants a [loadWord dst base off width, ⟨.bswap .q dst, 3⟩] s :=
  (data_grants_append a [_] [_] s).mpr
    ⟨load_word_allowed a s dst base off width grant, byte_swap_allowed a _ dst⟩

private theorem load_swap_keeps (s : Cpu) (dst base : GPR) (off : Val) (width : Nat)
    (apart : dst ≠ base) (live : s.ms = none) :
    let t := execute [loadWord dst base off width, ⟨.bswap .q dst, 3⟩] s
    t.regs.get base = s.regs.get base ∧ t.ms = none := by
  simp only [execute, List.foldl_cons, List.foldl_nil, load_word_effect _ _ _ _ _ live]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, apart]

theorem load_be_grants {s : Cpu} {a : Authority} (live : s.ms = none) (base : GPR) (off width : Nat)
    (nine : GPR.r9 ≠ base) (ten : GPR.r10 ≠ base) (eleven : GPR.r11 ≠ base)
    (allowed : ∀ j : Nat, j ∈ [off, off+8, off+16, off+24] → ∀ p,
      DataByte (wordRead (s.regs.get base + BitVec.ofNat 64 j)) p → canonical p = true ∧ a.readable p) :
    DataGrants a (readBE4 base off width) s := by
  let high : List Instr := [loadWord .r11 base (BitVec.ofNat 64 off) width, ⟨.bswap .q .r11, 3⟩]
  let upper : List Instr := [loadWord .r10 base (BitVec.ofNat 64 (off+8)) 4, ⟨.bswap .q .r10, 3⟩]
  let lower : List Instr := [loadWord .r9 base (BitVec.ofNat 64 (off+16)) 4, ⟨.bswap .q .r9, 3⟩]
  let low : List Instr := [loadWord .r8 base (BitVec.ofNat 64 (off+24)) 4, ⟨.bswap .q .r8, 3⟩]
  let t := execute high s
  let u := execute upper t
  let v := execute lower u
  change DataGrants a (high ++ (upper ++ (lower ++ low))) s
  rw [data_grants_append, data_grants_append, data_grants_append]
  have h : t.regs.get base = s.regs.get base ∧ t.ms = none :=
    load_swap_keeps s .r11 base _ _ eleven live
  have i : u.regs.get base = t.regs.get base ∧ u.ms = none :=
    load_swap_keeps t .r10 base _ _ ten h.2
  have j : v.regs.get base = u.regs.get base ∧ v.ms = none :=
    load_swap_keeps u .r9 base _ _ nine i.2
  refine ⟨load_swap_allowed a s _ _ _ _ (allowed off (by simp)), ?_, ?_, ?_⟩
  · change DataGrants a upper t
    apply load_swap_allowed
    rw [h.1]
    exact allowed (off+8) (by simp)
  · change DataGrants a lower u
    apply load_swap_allowed
    rw [i.1, h.1]
    exact allowed (off+16) (by simp)
  · change DataGrants a low v
    apply load_swap_allowed
    rw [j.1, i.1, h.1]
    exact allowed (off+24) (by simp)

end Discv5.Imported.Secp256k1Verify.X86_64
