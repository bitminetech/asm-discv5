import Proofs.Discv5ShellReceiveMacOSX86InvocationTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

theorem Segment.initial_live (run : Segment base stop u xs v) (ne : xs ≠ []) : u.ms = none := by
  cases run with
  | done => contradiction
  | ordinary _ live => exact live

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {process : ProcessView} {arg : NativeRequest}

def callTrace (s : Cpu) (site : Site pc op) : List Access :=
  [⟨s.rip+BitVec.ofNat 64 pc,5,none,some (sp s-8,8)⟩,Binding.trampolineTrace s.rip site.image]

theorem Call.trace_exact (run : Call s exports site u arg xs v)
    (layout : Layout s process) : xs = callTrace s site := by
  have live := run.steps.1.initial_live (by simp)
  have pos : u.rip = s.rip + BitVec.ofNat 64 site.image.callOffset := by
    rw [site.offsetPC]; exact run.start
  have before : beforeService site.image u =
      (u.push .q (importLink s.rip site.image)).setRip (rebaseAddress s.rip site.image.trampoline) := by
    rw [beforeService,import_execution s.rip _ _ live pos (layout.target _ site.member),if_neg site.normal]
  have stub : (beforeService site.image u).rip = rebaseAddress s.rip site.image.trampoline := by
    rw [before];rfl
  have stack := run.stack
  rw [run.entry,serviceState,before] at stack
  change u.regs.rsp - 8 = sp s - 8 at stack
  rw [run.trace,path,stubTrace,Binding.trampoline_access stub,invocation_access,
    if_neg site.normal,stack,run.start]
  rfl

theorem Call.access {a : Val} (run : Call s exports site u arg xs v) (layout : Layout s process)
    (code : Binding.CodeApart a s.rip linkedBody.length)
    (link : WordApart (sp s-8) a)
    (imports : ∀ i ∈ intelImages, Binding.StubApart s.rip i a) :
    ∀ o ∈ xs, Independent a o := by
  have bound := (slot_geometry (importSlot site.image site.member)).2.1
  obtain ⟨ins,pos⟩ := import_instruction site.image site.member
  rw [pos,site.offsetPC,ins] at bound
  rw [run.trace_exact layout,callTrace]
  intro o mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · refine ⟨code.slice pc 5 bound,by simp [ReadOutside],?_⟩
    intro p n eq
    cases eq
    exact link
  · exact (imports _ site.member).safe

end Timer

end Discv5.ShellReceive.MacOS.X86_64
