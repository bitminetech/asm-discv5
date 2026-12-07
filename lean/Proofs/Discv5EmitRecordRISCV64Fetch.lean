import Proofs.Discv5EmitRecordRISCV64
import Models.Discv5EmitRecordRISCV64Boundary

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (Access observe)

theorem body_span {base : Address} {off width : Nat} (valid : (callerCode base).Valid) (bound : off + width ≤ 100) :
    Span (callerCode base) (base + BitVec.ofNat 64 off) width := by
  intro i hi
  change base.toNat + 100 ≤ 2^64 at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, callerCode, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (off + i) < 2^64 by omega)]
  omega

theorem geometry {site : Site} (inside : site ∈ sites) :
    site.offset % 2 = 0 ∧ site.offset + 2 ≤ image.length ∧ (site.offset % 4 = 0 ∨ site.encoding.width = 4 → site.offset + 4 ≤ 100) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def fetchByte (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 8 :=
  if i < image.length then image[i]!.toBitVec else mapping.byteAt (base + BitVec.ofNat 64 i)

def fetchHalf (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 16 :=
  fetchByte mapping base (i + 1) ++ fetchByte mapping base i

private theorem half_loaded {mapping : LinuxMapping} {base : Address} (loaded : Loaded mapping base)
    (off : Nat) : mappedBytes mapping (base + BitVec.ofNat 64 off) 2 = fetchHalf mapping base off := by
  have byte (i : Nat) : mapping.byteAt (base + BitVec.ofNat 64 i) = fetchByte mapping base i := by
    by_cases fit : i < image.length
    · exact (loaded i fit).trans (if_pos fit).symm
    · exact (if_neg fit).symm
  rw [mappedBytes_two, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [byte (off + 1), byte off]
  rfl

private theorem half_image (mapping : LinuxMapping) (base : Address) (i : Nat)
    (bound : i + 2 ≤ image.length) :
    fetchHalf mapping base i = image[i + 1]!.toBitVec ++ image[i]!.toBitVec := by
  simp only [fetchHalf, fetchByte, if_pos (show i + 1 < image.length by omega),
    if_pos (show i < image.length by omega)]

private theorem fetch_result (mapping : LinuxMapping) (base : Address) {site : Site} (inside : site ∈ sites) :
    (if isRVC (fetchHalf mapping base site.offset) then .F_RVC (fetchHalf mapping base site.offset)
      else .F_Base (fetchHalf mapping base (site.offset + 2) ++ fetchHalf mapping base site.offset)) =
      site.encoding.fetchResult := by
  rw [half_image mapping base _ (geometry inside).2.1]
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (rw [half_image mapping base _ (by decide +kernel)]; rfl)

theorem actual_fetch {mapping : LinuxMapping} {s : Machine} {base : Address} {site : Site}
    (valid : (callerCode base).Valid) (alignedBase : base.toNat % 4 = 0)
    (loaded : Loaded mapping base)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : ∀ a n, (n = 2 ∨ n = 4) → Span (callerCode base) a n →
      OrdinaryRead mapping s a n (.InstructionFetch ())) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)) :
    (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s := by
  let live := mapping
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, within2, within4⟩ := geometry member
  change site.offset + 2 ≤ 98 at within2
  have baseValid := valid
  change base.toNat + 100 ≤ 2^64 at baseValid
  have ipNat : ip.toNat = base.toNat + site.offset := by
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have baseAligned := alignedBase
  have ipEven : Sail.BitVec.access ip 0 = 0#1 :=
    halfword_aligned_of_toNat ip (by rw [ipNat]; omega)
  have two : (fetch_bytes ip ip 2).run s =
      .ok (.FetchBytes_Success (fetchHalf live base site.offset)) s := by
    rw [← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (grant ip 2 (.inl rfl)
      (body_span valid (by omega)))
  have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have needsUpper (h : isRVC (fetchHalf live base site.offset) = false) : site.encoding.width = 4 := by
    have exactEnc := fetch_result live base member
    rw [h] at exactEnc
    cases e : site.encoding with
    | compressed half =>
      simp only [e, Encoding.fetchResult, Bool.false_eq_true, if_false] at exactEnc
      contradiction
    | base word => rfl
  have high (needs : isRVC (fetchHalf live base site.offset) = false) : (fetch_bytes ip (ip + 2#64) 2).run s =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2))) s := by
    rw [upper, ← half_loaded loaded]
    exact fetch_bytes_from_RAM ip (grant _ 2 (.inl rfl)
      (body_span valid (by have := within4 (.inr (needsUpper needs)); omega)))
  have four (aligned : is_aligned_vaddr (.Virtaddr ip) 4 = true) : (fetch_bytes ip ip 4).run s =
      .ok (.FetchBytes_Success (fetchHalf live base (site.offset + 2) ++ fetchHalf live base site.offset)) s := by
    have a : ip.toNat % 4 = 0 := by
      rw [word_aligned_of_toNat] at aligned
      exact of_decide_eq_true aligned
    have o : site.offset % 4 = 0 := by omega
    have ram := fetch_bytes_from_RAM ip (grant ip 4 (.inr rfl)
      (body_span valid (within4 (.inl o))))
    rw [mappedBytes_four, half_loaded loaded] at ram
    rwa [upper, half_loaded loaded] at ram
  have result := fetch_from_granules s ip (fetchHalf live base site.offset) (fetchHalf live base (site.offset + 2))
    pc ipEven compressed four (fun _ => two) (fun _ needs => high needs)
  rwa [fetch_result live base member] at result

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

theorem retire_at {s updated : Machine} {base : Address} {site : Site}
    (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resume : Address} (nextPc : updated.regs.get? .nextPC = some resume) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC resume) := by
  have get_pc : (get_arch_pc ()).run s = .ok (base + BitVec.ofNat 64 site.offset) s :=
    run_read s .PC _ pc
  simp only [retireDecoded, run_bind, get_pc, run_next_pc, scalar_of_site member, effect,
    run_tick _ _ nextPc, run_pure]

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
    | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
        (s.regs.get? .x2).getD 0 + imm.signExtend 64
    | .LOAD (imm, .Regidx 26, _, _, _) =>
        (s.regs.get? .x26).getD 0 + imm.signExtend 64
    | .LOAD (imm, .Regidx 9, _, _, _) =>
        (s.regs.get? .x9).getD 0 + imm.signExtend 64
    | .STORE (imm, _, .Regidx 10, _) =>
        (s.regs.get? .x10).getD 0 + imm.signExtend 64
    | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

inductive BodyReplay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : BodyReplay base stop s [] s
  | next {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay base stop t tail u) :
    BodyReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

theorem BodyReplay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : BodyReplay base stop s head t) (b : BodyReplay base stop t tail u) :
    BodyReplay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

theorem BodyReplay.step {mapping : LinuxMapping} {s updated : Machine} {base stop : Address} {site : Site}
    (valid : (callerCode base).Valid) (alignedBase : base.toNat % 4 = 0)
    (loaded : Loaded mapping base) (outside : ¬ (callerCode base).Contains stop)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (grant : ∀ a n, (n = 2 ∨ n = 4) → Span (callerCode base) a n →
      OrdinaryRead mapping s a n (.InstructionFetch ())) (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resume : Address} (nextPc : updated.regs.get? .nextPC = some resume) :
    BodyReplay base stop s [observed s (base + BitVec.ofNat 64 site.offset) site]
      (put updated .PC resume) := by
  have away : base + BitVec.ofNat 64 site.offset ≠ stop := by
    intro eq
    have span := body_span valid (off := site.offset) (width := 1)
      (by have := (geometry member).2.1; change site.offset + 2 ≤ 98 at this; omega) 0 (by decide)
    exact outside (eq ▸ (by simpa using span))
  exact .next site member pc away (actual_fetch valid alignedBase loaded compressed grant member pc)
    (decoded s compressed landingPads member) (retire_at member pc effect nextPc) (.done _)

end Discv5.EmitRecord.RISCV64
