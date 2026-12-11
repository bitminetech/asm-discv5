import ImportedProofs.Discv5RandomX86_64.Safety
import ImportedProofs.Discv5ReseedX86_64.Whole

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (copyBytes iteration iterationExit)
open Discv5.Reseed.X86_64 (privateStack read_word_congr)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
attribute [local irreducible] Mem.readSize Mem.writeSize

def replay (s : Cpu) (events : List Event) : Cpu :=
  run (events.map (fun e => e.2.1)) s

theorem replay_append (s : Cpu) (before after : List Event) :
    replay s (before ++ after) = replay (replay s before) after := by
  simp [replay,run,List.foldl_append]

theorem Path.replayed {base d s events t} (path : Path base d s events t) :
    replay s events = t := by
  induction path with
  | nil => rfl
  | cons live direction allowed fetched observed _ ih => exact ih

theorem observed_replay {base s events t} (path : ObservedExecution base s events t) :
    replay s events = t := by
  induction path with
  | nil => rfl
  | @cons s next t i data tail fetched executed observed _ ih =>
    cases stop : s.stopped with
    | true => simp [stepLoaded,stop,guard] at executed
    | false =>
      have stepAt : X86.step i s = next := by simpa [stepLoaded,stop,guard,fetched] using executed
      change replay (X86.step i s) tail = t
      rwa [stepAt]

theorem Serial.replayed {base sha d orig authority s events t} (path : Serial base sha d orig authority s events t) :
    replay s events = t := by
  induction path with
  | done => rfl
  | localRun p a rest ih => rw [replay_append,p.replayed,ih]
  | digestRun p a rest ih => rw [replay_append,observed_replay p.execution,ih]

theorem local_platform {i : Instr} {s : Cpu} (supported : Supported i)
    (live : s.ms = none) (forward : s.flags.df = false) :
    platformState (X86.step i s) = platformState s := by
  rcases supported with (scalar | call | rfl) | rfl
  · exact scalar_platform_frame i s scalar
  · exact Discv5.Reseed.X86_64.wrapper_platform i s live (Or.inr call)
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit s live zero]; rfl
    · rw [iteration s live forward zero]; rfl
  · unfold selectSize
    rw [choose_size s live]
    rfl

theorem Path.platform {base d s events t} (path : Path base d s events t) :
    platformState t = platformState s := by
  induction path with
  | nil => rfl
  | cons live f supported fetched observed _ ih =>
    exact ih.trans (local_platform supported live f)

theorem Serial.platform {base sha d orig authority s events t} (path : Serial base sha d orig authority s events t) :
    platformState t = platformState s := by
  induction path with
  | done => rfl
  | localRun p a rest ih => exact ih.trans p.platform
  | digestRun p a rest ih => exact ih.trans p.platform

def Completed (base sha : Val) (_d : UInt32) (_authority : Authority) (s t : Cpu) (events : List Event) : Prop :=
  events = publicTrace base sha s ∧ replay s events = t

theorem completed_exists {base sha d authority s} (e : Entry base sha d s authority) :
    ∃ t events, Completed base sha d authority s t events ∧ Result s t := by
  obtain ⟨t,run,result⟩ := whole_serial e
  exact ⟨t,publicTrace base sha s,⟨rfl,run.replayed⟩,result⟩

theorem Completed.unique {base sha d authority s l r el er}
    (left : Completed base sha d authority s l el) (right : Completed base sha d authority s r er) :
    (l,el) = (r,er) := by
  have trace := left.1.trans right.1.symm
  have a := left.2
  rw [trace,right.2] at a
  rw [a,trace]

theorem Completed.result {base sha d authority s t events} (e : Entry base sha d s authority)
    (ran : Completed base sha d authority s t events) : Result s t := by
  obtain ⟨out,es,model,result⟩ := completed_exists e
  obtain ⟨h,_⟩ := Prod.mk.injEq _ _ _ _ |>.mp (model.unique ran)
  exact h ▸ result

theorem Completed.native {base sha d authority s t events} (e : Entry base sha d s authority)
    (ran : Completed base sha d authority s t events) : Serial base sha d s authority s events t := by
  obtain ⟨out,path,_⟩ := whole_serial e
  have model : Completed base sha d authority s out (publicTrace base sha s) := ⟨rfl,path.replayed⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp (model.unique ran)
  exact path

def Functional (s t : Cpu) : Prop :=
  t.mem.readSize .q (countState s).base = Reference.finalCounter (initialCounter s) (output s).bytes ∧
    ∀ i < (output s).bytes, t.mem.read ((output s).base + BitVec.ofNat 64 i) =
      (Reference.outputByte (initialKey s) (initialCounter s) i).toBitVec

def ABI (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem Result.abi {s t} (out : Result s t) : ABI s t :=
  ⟨out.live,out.pc,out.stack,out.preserved⟩

theorem Result.functional {s t} (out : Result s t) : Functional s t :=
  ⟨out.countValue,out.outBytes⟩

theorem scheduled_functional {base sha d authority s t m}
    (entry : Entry base sha d s authority) (result : Result s t)
    (same : KeepsBorrowed (scope base sha s) t.mem.read m.read) :
    Functional s {t with mem := m} := by
  refine ⟨?_,?_⟩
  · have count : m.readSize .q (countState s).base = t.mem.readSize .q (countState s).base := by
      apply read_word_congr
      intro i hi
      exact (same _ (Or.inr (Or.inr (Or.inl
        (caller_region_contains_offset _ entry.countValid i hi)))))
    exact count.trans result.countValue
  · intro i hi
    exact (same _ (Or.inr (Or.inr (Or.inr
      (caller_region_contains_offset _ entry.outputValid i hi))))).trans (result.outBytes i hi)

end Discv5.Random.X86_64
