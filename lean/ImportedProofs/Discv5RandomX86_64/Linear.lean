import ImportedProofs.Discv5RandomX86_64.Audit

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Discv5.Reseed.X86_64 (dataOwned)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Site where
  offset : Nat
  instr : Instr
  data : List DataAccess

def Site.event (base : Val) (site : Site) : Event :=
  (base + BitVec.ofNat 64 site.offset,site.instr,site.data)

/-- A compact obligation for the straight-line parts of the wrapper. The
    operand addresses are the public trace, checked against every ISA step. -/
def Linear (base : Val) (d : UInt32) (scope : BorrowScope) (s : Cpu) : List Site → Prop
  | [] => True
  | site :: rest =>
    s.ms = none ∧ s.flags.df = false ∧ Supported site.instr ∧
    s.rip = base + BitVec.ofNat 64 site.offset ∧ site.offset ∈ offsets ∧
    decode (image d) site.offset = some site.instr ∧ site.offset + site.instr.len ≤ extent ∧
    accesses site.instr s = some site.data ∧ dataOwned scope site.data ∧
    Linear base d scope (X86.step site.instr s) rest

theorem linear_path {base sha d authority orig}
    (entry : Entry base sha d orig authority) (s : Cpu) (sites : List Site)
    (loaded : Loaded base d s.mem) (linear : Linear base d (scope base sha orig) s sites) :
    Path base d s (sites.map (Site.event base)) (run (sites.map Site.instr) s) ∧
      Audited (scope base sha orig) (sites.map (Site.event base)) := by
  induction sites generalizing s with
  | nil => exact ⟨.nil _,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons site tail ih =>
    obtain ⟨live,forward,forms,pc,member,decode,fits,seen,rights,rest⟩ := linear
    have fetched := fetch_loaded base d s site.offset site.instr pc member decode fits loaded
    have grant := grant_at entry fetched rights
    obtain ⟨effect,writes,updated,_⟩ := effect_of site.instr s s.mem site.data forms live forward seen
      (fun _ _ => rfl)
    have frame (p : Val) (off : ¬(scope base sha orig).exclusive p) :
        (step site.instr s).mem.read p = s.mem.read p := by
      rw [updated]
      exact effect.frame _ _ (fun h => off (grant.2.1 _ (writes _ h)))
    obtain ⟨path,audit⟩ := ih _ (wrapper_still_loaded entry loaded frame) rest
    refine ⟨?_,?_⟩
    · have add := Path.cons live forward forms fetched seen path
      simpa only [Site.event, ← pc, List.map_cons, run, List.foldl_cons] using add
    · exact audited_cons (by simpa only [Site.event,← pc] using grant) audit

theorem linked_at {d : UInt32} {locations : List Nat} {instructions : List Instr}
    (decoded : locations.map (decode (image d)) = instructions.map some)
    (idx offset : Nat) (loc : locations[idx]? = some offset)
    (ins : instructions[idx]? = some i) :
    decode (image d) offset = some i := by
  have atIdx := congrArg (fun values : List (Option Instr) => values[idx]?) decoded
  simp only [List.getElem?_map,loc,ins,Option.map_some,Option.some.injEq] at atIdx
  exact atIdx

end Discv5.Random.X86_64
