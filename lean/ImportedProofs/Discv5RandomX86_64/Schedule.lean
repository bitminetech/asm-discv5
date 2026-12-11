import ImportedProofs.Discv5RandomX86_64.Bytes

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals)

inductive WholeSchedule (base sha : Val) (d : UInt32) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : WholeSchedule base sha d env tick s [] s
  | localRun {tick : Nat} {s m t : Cpu} {before after : List Event} :
      Schedule base d env tick s before m →
      WholeSchedule base sha d env (tick + before.length) m after t →
      WholeSchedule base sha d env tick s (before ++ after) t
  | digestRun {tick : Nat} {s m t : Cpu} {before after : List Event} :
      ScheduledExecution sha env tick s before m →
      WholeSchedule base sha d env (tick + before.length) m after t →
      WholeSchedule base sha d env tick s (before ++ after) t

inductive Serial (base sha : Val) (d : UInt32) (orig : Cpu) (authority : Authority) :
    Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Serial base sha d orig authority s [] s
  | localRun {s m t : Cpu} {before after : List Event} :
      Path base d s before m → Audited (scope base sha orig) before →
      Serial base sha d orig authority m after t →
      Serial base sha d orig authority s (before ++ after) t
  | digestRun {s m t : Cpu} {before after : List Event} {msg extent} :
      NativeSerial sha s m msg extent authority before → Audited (scope base sha orig) before →
      Serial base sha d orig authority m after t →
      Serial base sha d orig authority s (before ++ after) t

theorem Serial.schedule {base sha d orig authority s t events}
    (run : Serial base sha d orig authority s events t) (env : Environment (scope base sha orig))
    (tick : Nat) (initial : Mem) (same : KeepsBorrowed (scope base sha orig) s.mem.read initial.read) :
    ∃ final, WholeSchedule base sha d env tick {s with mem := initial} events {t with mem := final} ∧
      KeepsBorrowed (scope base sha orig) t.mem.read final.read := by
  induction run generalizing tick initial with
  | done s => exact ⟨initial,.done tick _,same⟩
  | localRun before audit after ih =>
    obtain ⟨m,peerLocal,kept⟩ := before.scheduled env audit tick initial same
    obtain ⟨f,peerTail,final⟩ := ih _ m kept
    exact ⟨f,.localRun peerLocal peerTail,final⟩
  | digestRun before audit after ih =>
    obtain ⟨m,peerHash,kept⟩ := before.execution.schedule env audit tick initial same
    obtain ⟨f,peerTail,final⟩ := ih _ m kept
    exact ⟨f,.digestRun peerHash peerTail,final⟩

theorem Iteration.serial {base sha d authority orig s digest next consumed events}
    (iter : Iteration base sha d authority orig s digest next consumed events)
    {after trailing} (more : Serial base sha d orig authority next trailing after) :
    Serial base sha d orig authority s
      (iterationPrefix base sha (orig.regs.get .rdi) (locals orig) ++
        (events ++ (transferTrace base digest ++ trailing))) after :=
  .localRun iter.prefixPath iter.prefixAudit
    (.digestRun iter.child iter.childAudit (.localRun iter.suffixPath iter.suffixAudit more))

end Discv5.Random.X86_64
