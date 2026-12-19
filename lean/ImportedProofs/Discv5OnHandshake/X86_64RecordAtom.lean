import ImportedProofs.Discv5OnHandshake.X86_64RecordParser

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

open private Discv5.LoadBE.X86_64.complete_unique from Equal.Discv5LoadBEX86_64
open private Discv5.RLPHeader.X86_64.complete_unique from Equal.Discv5RLPHeaderX86_64

/-- Each constructor describes one wrapper instruction or an entire linked
routine. The index records which fetch the machine made at this boundary. -/
inductive Operation where
  | wrapper | clear | parse | load | copy | header | hash | point | verify

inductive Atom (base : Val) (layout : LinkLayout) (initial s : Cpu) :
    Operation → Nat → Cpu → Prop
  | wrapper {op} (found : fetch decodeChunk (chunks layout) base s = some op) :
      Atom base layout initial s .wrapper 1 (step op s)
  | clear {t es} (run : Discv5.Zero.X86_64.Completed s t es) :
      Atom base layout initial s .clear es.length t
  | parse {a budget t es}
      (run : Discv5.RLPDecode.X86.target.run (parsePlace base layout initial) a idle budget s = some (t,es)) :
      Atom base layout initial s .parse es.length t
  | load {t es} (run : Discv5.LoadBE.X86_64.Completed s t es) :
      Atom base layout initial s .load es.length t
  | copy {t es} (run : Discv5.Copy.X86_64.Completed s t es) :
      Atom base layout initial s .copy es.length t
  | header {t es} (run : Discv5.RLPHeader.X86_64.Completed s t es) :
      Atom base layout initial s .header es.length t
  | hash {a n t es} (run : HashRun (hashBase base) (linkedSHA layout base) (linkedKeccak layout base)
      (shaRelocation layout) (keccakRelocation layout) a s t n es) :
      Atom base layout initial s .hash
        (Discv5.Hash.X86_64.allEvents (hashBase base) (linkedSHA layout base)
          (linkedKeccak layout base) s n es).length t
  | point {a t es} (run : PointRun s.rip a s t es) :
      Atom base layout initial s .point es.length t
  | verify {a t es} (run : VerifyRun s.rip a s t es) :
      Atom base layout initial s .verify es.length t

/-- Overlapping helper images can attach different access descriptions.
    At every executed address their fetched instruction must still agree. -/
private theorem independent_endpoint {R : Type} {f : Crypto.X86_64.Linked.Family R} {ops : List Event} {v : Cpu} {other : List Event} {stop : Val}
    (unique : UniqueFetch f) (code : ∀ r, Crypto.X86_64.Linked.CodeAuthority (f.bytes r) (f.address r) a)
    (images : ∀ r, loaded (f.bytes r) (f.address r) t)
    (left : LinkedReplay f a t ops u) (right : LinkedReplay f b t other v)
    (l : u.rip = stop) (r : v.rip = stop)
    (one : ∀ e ∈ ops, e.1 ≠ stop) (two : ∀ e ∈ other, e.1 ≠ stop) :
    ops.length = other.length ∧ u = v := by
  induction left generalizing v other with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | step => exact (two _ List.mem_cons_self l).elim
  | @step s out x i tail data live fetched form observed grants rest ih =>
    cases right with
    | nil => exact (one _ List.mem_cons_self r).elim
    | @step _ _ y j next otherData _ fetchOther _ _ _ restOther =>
      cases unique images fetched fetchOther
      have head := LinkedReplay.step (family := f) (r := x) live fetched form observed grants (.nil _)
      obtain ⟨length, last⟩ := ih (fun z => head.keeps_code (code z) (images z)) restOther l r
        (fun e hit => one e (List.mem_cons_of_mem _ hit))
        (fun e hit => two e (List.mem_cons_of_mem _ hit))
      exact ⟨congrArg (· + 1) length, last⟩

private theorem verify_endpoint
    (left : VerifyRun s.rip a s t xs) (right : VerifyRun s.rip b s u ys) :
    xs.length = ys.length ∧ t = u := by
  refine independent_endpoint (verify_fetch s.rip) ?_ ?_ left.path right.path
    left.result.pc right.result.pc left.first right.first
  · rintro (_ | _) <;> first | exact left.entry.executable .verify | exact left.entry.executable _
  · rintro (_ | _) <;> first | exact left.entry.code .verify | exact left.entry.code _

theorem Atom.unique {op : Operation}
    (left : Atom base layout v s op n t) (right : Atom base layout v s op m u) :
    n = m ∧ t = u := by
  cases left <;> cases right
  · rename_i x h y k
    cases Option.some.inj (h.symm.trans k)
    exact ⟨rfl,rfl⟩
  · rename_i h _ k
    obtain ⟨rfl,rfl⟩ := h.1.unique k.1 h.2 k.2
    exact ⟨rfl,rfl⟩
  · rename_i h _ _ _ k
    obtain ⟨rfl,rfl⟩ := parser_return h k
    exact ⟨rfl,rfl⟩
  · rename_i h _ k
    obtain ⟨rfl,rfl⟩ := Discv5.LoadBE.X86_64.complete_unique h k
    exact ⟨rfl,rfl⟩
  · rename_i h _ k
    obtain ⟨rfl,rfl⟩ := h.1.unique k.1 h.2 k.2
    exact ⟨rfl,rfl⟩
  · rename_i h _ k
    obtain ⟨rfl,rfl⟩ := Discv5.RLPHeader.X86_64.complete_unique h k
    exact ⟨rfl,rfl⟩
  · rename_i x _ h _ y _ k
    have count := h.entry.count.symm.trans k.entry.count
    have xp := h.entry.countBound
    have yp := k.entry.countBound
    have same : x = y := by bv_omega
    subst y
    obtain ⟨rfl,rfl⟩ := h.execution.unique k.execution
    exact ⟨rfl,rfl⟩
  · rename_i h _ _ k
    exact independent_endpoint (point_fetch s.rip) h.entry.executable h.entry.code
      h.path k.path h.result.pc k.result.pc h.first k.first
  · exact verify_endpoint (by assumption) (by assumption)

end Discv5.ENRDecode.X86_64
