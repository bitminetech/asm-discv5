import ImportedProofs.Discv5SendWhoareyouX86_64.Fetch
import ImportedProofs.Discv5ReseedX86_64.TraceSpec

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.X86_64
open Discv5.Reseed.X86_64 (wrapperAccesses)
open Crypto.ARM64.Imported (DataAccess)

inductive Retires (base : Val) (edges : CallWords) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Retires base edges s [] s
  | next {s out : Cpu} {op : Instr} {accesses : List DataAccess} {tail : List Event}
      (live : s.ms = none) (decoded : fetch base edges s = some op)
      (observed : wrapperAccesses op s = some accesses)
      (later : Retires base edges (X86.step op s) tail out) :
      Retires base edges s ((s.rip, op, accesses) :: tail) out

def evaluate (base : Val) (edges : CallWords) : Nat → Cpu → Option (Cpu × List Event)
  | 0, s => some (s, [])
  | fuel + 1, s => do
    guard (s.ms = none)
    let op ← fetch base edges s
    let accesses ← wrapperAccesses op s
    let (out, tail) ← evaluate base edges fuel (X86.step op s)
    pure (out, (s.rip, op, accesses) :: tail)

theorem Retires.evaluated {base : Val} {edges : CallWords} {s out : Cpu} {trace : List Event}
    (steps : Retires base edges s trace out) :
    evaluate base edges trace.length s = some (out, trace) := by
  induction steps with
  | nil => rfl
  | next live decoded observed later ih =>
    simp [evaluate, live, decoded, observed, ih]

theorem Retires.deterministic {base : Val} {edges : CallWords} {s a b : Cpu} {first second : List Event}
    (left : Retires base edges s first a) (right : Retires base edges s second b)
    (lengths : first.length = second.length) : a = b ∧ first = second := by
  have ka := left.evaluated
  rw [lengths, right.evaluated] at ka
  exact ⟨congrArg Prod.fst (Option.some.inj ka).symm, congrArg Prod.snd (Option.some.inj ka).symm⟩

theorem Callee.retired (call : Callee) {base copy ctr send : Val} {edges : CallWords} {s : Cpu}
    (live : s.ms = none) (atPC : s.rip = base + BitVec.ofNat 64 call.site)
    (canonicalTarget : canonical (call.destination copy ctr send) = true)
    (relocations : Relocations base copy ctr send edges) (imageLoaded : Loaded base edges s.mem) :
    Retires base edges s [(s.rip, call.instruction base copy ctr send, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (called s (call.destination copy ctr send)) := by
  have branch : call.site ∈ calls := by cases call <;> decide +kernel
  have decoded : decode (decodedBytes edges call.site) call.site =
      some (call.instruction base copy ctr send) := by
    rw [decodedBytes, if_pos branch]
    exact call.decoded relocations
  have site : call.site ∈ offsets := by cases call <;> decide +kernel
  have within : call.site + (call.instruction base copy ctr send).len ≤ extent := by
    change call.site + 5 ≤ extent
    cases call <;> decide +kernel
  have image := fetch_loaded atPC site decoded within imageLoaded
  rw [← call.execute live atPC canonicalTarget]
  exact .next live image rfl (.nil _)

end Discv5.SendWhoareyou.X86_64
