import Requirements.Discv5IPFitsX86_64
import Proofs.Discv5IPFitsX86_64Step
import Proofs.Discv5IPLANX86_64Memory
import Proofs.Discv5PrefixEqualX86_64
import Proofs.Discv5IPFitsX86_64Contract

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 6500

theorem caller_extent (i : Site) : offsets[i.val]! + (instructionAt i).len ≤ Image.x86_64.length := by
  have all : ∀ j : Site, offsets[j.val]! + (instructionAt j).len ≤ Image.x86_64.length := by decide +kernel
  exact all i

theorem caller_code_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    CodeGrant g s (sitePC s.rip i) (instructionAt i).len := by
  have span : Span (callerCode s) (sitePC s.rip i) (instructionAt i).len := by
    intro j within
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply offset_in entry.codeValid
    change offsets[i.val]! + j < Image.x86_64.length
    have h := caller_extent i
    omega
  refine ⟨.inl span, ?_⟩
  intro j within
  exact entry.executable (callerCode s) (by simp [codeLoans]) _ (span j within)

theorem caller_fetch_member {base : Val} {s : Cpu} {op : Instr}
    (loaded : ImageLoaded base s.mem) (found : fetchCaller base s = some op) : op ∈ instructions := by
  by_cases inside : (s.rip - base).toNat ∈ offsets
  · have decoded : decode (Image.x86_64.drop (s.rip - base).toNat) = some op := by
      unfold fetchCaller at found
      rwa [if_pos inside, loaded] at found
    have member : some op ∈ offsets.map (fun i => decode (Image.x86_64.drop i)) :=
      List.mem_map.mpr ⟨_, inside, decoded⟩
    rw [decoded_image] at member
    obtain ⟨original, listed, same⟩ := List.mem_map.mp member
    exact Option.some.inj same ▸ listed
  · unfold fetchCaller at found
    rw [if_neg inside] at found
    contradiction

theorem prefix_fetch_member {base : Val} {s : Cpu} {op : Instr}
    (loaded : Discv5.Model.PrefixEqual.X86_64.ImageLoaded base s.mem)
    (found : Discv5.Model.PrefixEqual.X86_64.fetch base s = some op) :
    op ∈ Discv5.Model.PrefixEqual.X86_64.instructions := by
  let offset := (s.rip - base).toNat
  cases locate : Discv5.Model.PrefixEqual.X86_64.siteAt offset with
  | none =>
    unfold Discv5.Model.PrefixEqual.X86_64.fetch at found
    rw [locate] at found
    contradiction
  | some site =>
    have member := List.find?_some locate
    simp only [BEq.beq, decide_eq_true_eq] at member
    have pc : s.rip = Discv5.Model.PrefixEqual.X86_64.sitePC base site := by
      unfold Discv5.Model.PrefixEqual.X86_64.sitePC
      rw [member]
      change s.rip = base + BitVec.ofNat 64 (s.rip - base).toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have exactOp := Discv5.Model.PrefixEqual.X86_64.fetch_instruction loaded site pc
    have same := Option.some.inj (found.symm.trans exactOp)
    rw [same]
    unfold Discv5.Model.PrefixEqual.X86_64.instructionAt
    rw [getElem!_pos Discv5.Model.PrefixEqual.X86_64.instructions site.val site.isLt]
    exact List.getElem_mem site.isLt

theorem fetch_member {base : Val} {s : Cpu} {op : Instr}
    (caller : ImageLoaded base s.mem)
    (lan : IPLAN.X86_64.ImageLoaded (lanTarget base) s.mem)
    (prefixLoaded : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixTarget base) s.mem)
    (found : fetch base s = some op) : LinkedInstruction op := by
  unfold fetch at found
  cases first : fetchCaller base s with
  | some i =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    exact .inl (found ▸ caller_fetch_member caller first)
  | none =>
    simp only [first, Option.orElse_none] at found
    cases second : IPLAN.X86_64.fetch (lanTarget base) s with
    | some i =>
      simp only [second, Option.orElse_some, Option.some.injEq] at found
      exact .inr (.inl (found ▸ IPLAN.X86_64.fetch_member lan second))
    | none =>
      simp only [second, Option.orElse_none] at found
      exact .inr (.inr (prefix_fetch_member prefixLoaded found))

theorem stable_images {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) :
    ImageLoaded initial.rip s.mem ∧ IPLAN.X86_64.ImageLoaded (lanTarget initial.rip) s.mem ∧
      Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixTarget initial.rip) s.mem := by
  constructor
  · have original := entry.callerImage
    unfold ImageLoaded at original ⊢
    rw [← original]
    unfold codeBytes
    apply List.map_congr_left
    intro i seen
    rw [stable]
    exact entry.distinctStack _ (by simp [codeLoans]) _ (offset_in entry.codeValid (List.mem_range.mp seen))
  constructor
  · have original := entry.lanImage
    unfold IPLAN.X86_64.ImageLoaded at original ⊢
    rw [← original]
    unfold IPLAN.X86_64.memoryImage
    apply List.map_congr_left
    intro i seen
    rw [stable]
    exact entry.distinctStack _ (by simp [codeLoans]) _ (offset_in (lan_valid entry) (List.mem_range.mp seen))
  · intro site
    rw [← entry.prefixImage site]
    unfold Discv5.Model.PrefixEqual.X86_64.codeBytes
    apply List.map_congr_left
    intro i seen
    rw [stable]
    have fit : ∀ j : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[j.val]! +
        Discv5.Model.PrefixEqual.X86_64.instructions[j.val]!.len ≤ 70 := by decide +kernel
    have within := List.mem_range.mp seen
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.distinctStack _ (by simp [codeLoans]) _
      (offset_in (prefix_valid entry) (by change _ < 70; have := fit site; omega))

theorem effects_from_stable_prefix {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace)
    (prefixStable : ∀ mid events, Replay initial.rip (returnPC initial) initial events mid → stableBytes initial mid) :
    ∀ n (within : n < trace.length), ∃ current next op,
      Retirement initial final trace n within current next op ∧ LinkedInstruction op := by
  intro n within
  obtain ⟨current, next, op, evidence⟩ := retirement_exists run n within
  obtain ⟨head, tail, length, events, first, last, live, away, decoded, observation, stepped⟩ := evidence
  obtain ⟨caller, lan, prefixLoaded⟩ := stable_images entry (prefixStable current head first)
  refine ⟨current, next, op, ⟨head, tail, length, events, first, last, live, away, decoded, observation, stepped⟩, ?_⟩
  exact fetch_member caller lan prefixLoaded decoded

theorem read_grant {g : Grants} {s : Cpu} (entry : Entry g s) {addr : Val} {width : Nat}
    (span : Span (contextLoan s) addr width ∨ Span (candidateLoan s) addr width ∨
      Span (policyLoan s) addr width ∨ Span (tableLoan s) addr width ∨
      Span (stack s) addr width ∨ Span (returnSlot s) addr width) : ReadGrant g s addr width := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases span with h | h | h | h | h | h
    · exact Or.inl (h i hi)
    · exact Or.inr (Or.inl (h i hi))
    · exact Or.inr (Or.inr (Or.inl (h i hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h i hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h i hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h i hi)))))
  · intro i hi
    rcases span with h | h | h | h | h | h
    · exact entry.readable (contextLoan s) (by simp [inputLoans]) _ (h i hi)
    · exact entry.readable (candidateLoan s) (by simp [inputLoans]) _ (h i hi)
    · exact entry.readable (policyLoan s) (by simp [inputLoans]) _ (h i hi)
    · exact entry.readable (tableLoan s) (by simp [inputLoans]) _ (h i hi)
    · exact entry.readable (stack s) (by simp) _ (h i hi)
    · exact entry.readable (returnSlot s) (by simp [inputLoans]) _ (h i hi)

theorem write_grant {g : Grants} {s : Cpu} (entry : Entry g s) {addr : Val} {width : Nat}
    (span : Span (stack s) addr width) : WriteGrant g s addr width :=
  ⟨span, fun i hi => entry.writable _ (span i hi)⟩

end Discv5.IPFits.X86_64

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 6500

theorem no_data_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Site) :
    Granted g s ⟨sitePC s.rip i, (instructionAt i).len, none, none⟩ := by
  refine ⟨caller_code_grant entry i, ?_, ?_⟩ <;> simp

theorem push_event_grant {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fits : n < 6) :
    Granted g s (pushEvent s n) := by
  have code : CodeGrant g s (s.rip + BitVec.ofNat 64 offsets[n]!) (if n < 2 then 1 else 2) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact caller_code_grant entry 0
    · exact caller_code_grant entry 1
    · exact caller_code_grant entry 2
    · exact caller_code_grant entry 3
    · exact caller_code_grant entry 4
    · exact caller_code_grant entry 5
  refine ⟨code, ?_, ?_⟩
  · simp [pushEvent]
  · intro addr width eq
    simp only [pushEvent, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq.symm
    apply write_grant entry
    intro j within
    exact spill_slot entry (by omega) (by omega) within

theorem allocate_trace_granted {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∀ event ∈ pushTrace s 6 ++ [⟨sitePC s.rip 6, 4, none, none⟩], Granted g s event := by
  intro event member
  simp only [pushTrace, List.nil_append, List.mem_append, List.mem_singleton, or_assoc] at member
  rcases member with e | e | e | e | e | e | e <;> subst event
  · exact push_event_grant entry 0 (by decide)
  · exact push_event_grant entry 1 (by decide)
  · exact push_event_grant entry 2 (by decide)
  · exact push_event_grant entry 3 (by decide)
  · exact push_event_grant entry 4 (by decide)
  · exact push_event_grant entry 5 (by decide)
  · exact no_data_grant entry 6

end Discv5.IPFits.X86_64
