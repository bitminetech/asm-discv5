import ImportedProofs.Discv5RandomX86_64.Semantics
import Proofs.Baseline

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (privateStack)

def requirements : Discv5.Baseline.Requirements where
  image := archive.toList
  reference := ∀ base sha d authority s t events,
    Entry base sha d s authority → Completed base sha d authority s t events → Functional s t
  abi := ∀ base sha d authority s t events,
    Entry base sha d s authority → Completed base sha d authority s t events → ABI s t
  memorySafety := ∀ base sha d authority s t events,
    Entry base sha d s authority → Completed base sha d authority s t events →
    (∀ p, ¬(privateStack s).Contains p → ¬(countState s).Contains p →
      ¬(output s).Contains p → t.mem.read p = s.mem.read p) ∧ AuthorizedTrace authority events
  termination := (∀ base sha d authority s,
      Entry base sha d s authority → ∃ t events, Completed base sha d authority s t events ∧ ABI s t) ∧
    ∀ base sha d authority s l r el er,
      Completed base sha d authority s l el → Completed base sha d authority s r er → (l,el) = (r,er)
  concurrency := ∀ base sha d authority s t events,
    Entry base sha d s authority → Completed base sha d authority s t events →
    ∀ (env : Environment (scope base sha s)) tick initial,
      KeepsBorrowed (scope base sha s) s.mem.read initial.read →
      ∃ final, WholeSchedule base sha d env tick {s with mem := initial} events {t with mem := final} ∧
        KeepsBorrowed (scope base sha s) t.mem.read final.read ∧ ABI s {t with mem := final} ∧
        Functional s {t with mem := final}
  publicTrace := ∀ base sha d al ar l r a b el er,
    Entry base sha d l al → Entry base sha d r ar → PublicInputs l r →
    Completed base sha d al l a el → Completed base sha d ar r b er →
    el = er ∧ a.rip = b.rip ∧ a.regs.get .rsp = b.regs.get .rsp
  disclosure := ∀ base sha d al ar l r a b el er,
    Entry base sha d l al → Entry base sha d r ar →
    Completed base sha d al l a el → Completed base sha d ar r b er →
    initialKey l = initialKey r → initialCounter l = initialCounter r → (output l).bytes = (output r).bytes →
    a.mem.readSize .q (countState l).base = b.mem.readSize .q (countState r).base ∧
    ∀ i < (output l).bytes,
      a.mem.read ((output l).base + BitVec.ofNat 64 i) = b.mem.read ((output r).base + BitVec.ofNat 64 i)
  timing := ∀ (cost : Event → Nat) base sha d al ar l r a b el er,
    Entry base sha d l al → Entry base sha d r ar → PublicInputs l r →
    Completed base sha d al l a el → Completed base sha d ar r b er →
    (el.map cost).sum = (er.map cost).sum
  effects := ∀ base sha d authority s t events,
    Entry base sha d s authority → Completed base sha d authority s t events →
    Serial base sha d s authority s events t ∧ platformState t = platformState s

end Discv5.Random.X86_64
