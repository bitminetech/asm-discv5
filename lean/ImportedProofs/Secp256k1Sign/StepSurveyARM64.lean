import ImportedProofs.Secp256k1Sign.StepLeaveARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

def scratchBytes (s : State) : Nat := scratchSize (opened s)

structure Survey (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) (i : Input) : Prop where
  run : PreflightRun l base s i.events i.count t
  verdict : CapacityExit t base i.check
  stack : t.sp = s.sp - 96
  code : (image l base).CodeLoaded t.mem
  live : t.status = .Running
  saved : Stable P (opened s) t
  checked : 65536 ≤ i.scratch → ScanFrame P (scanning s) t

structure SurveyAccess (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s : State) (i : Input) : Prop where
  size : scratchBytes s = i.scratch
  scan : 65536 ≤ i.scratch → ScanInputs P l base s i.events i.count i.capacity

theorem Begin.test_frame (h : Begin l base s) :
    (testedScratch s).sp = s.sp - 96 ∧
    (testedScratch s).mem = (opened s).mem := by
  have kept := h.fetch.2.2.2.1
  exact ⟨kept.stack.trans (open_frame s h.frame).stack,kept.memory⟩

theorem Begin.scan_frame (h : Begin l base s)
    (g : SurveyAccess P l base s i) (space : 65536 ≤ i.scratch) :
    (scanning s).sp = s.sp - 96 ∧ Stable P (opened s) (scanning s) := by
  obtain ⟨stack,mem⟩ := h.test_frame
  have r : Range (testedScratch s) (scanning s) := range_effect _ (g.scan space).stream.offset (g.scan space).stream.size
  refine ⟨r.stack.trans stack,?_⟩
  intro q _
  rw [r.memory,mem]

theorem Begin.survey (h : Begin l base s)
    (g : SurveyAccess P l base s i) :
    ∃ t, Survey P l base s t i := by
  have size : scratchSize (opened s) = i.scratch := g.size
  obtain ⟨t,run,exit,kept⟩ := h.checked (fun space => g.scan (by rwa [← size]))
  rw [size,← Input.check] at exit
  rw [size] at kept
  refine ⟨t,run,exit,?_,?_,?_,?_,kept⟩
  all_goals
    by_cases room : 65536 ≤ i.scratch
    · have space : 65536 ≤ scratchSize (opened s) := by rwa [size]
      have f := kept room
      obtain ⟨stack,mem⟩ := h.scan_frame g room
      have access := g.scan room
      obtain ⟨_,_,_,live,code⟩ := h.ready space access.stream
      first
      | exact f.stack.trans stack
      | exact mem.trans f.memory
      | exact f.loaded access.text code
      | exact f.live.trans live
    · have small : scratchSize (opened s) < 65536 := by rw [size];omega
      obtain ⟨_,_,path⟩ := run
      rw [if_pos small] at path
      subst t
      obtain ⟨stack,mem⟩ := h.test_frame
      obtain ⟨entry,test,_,_,live⟩ := h.fetch
      have code := test.keeps_code (entry.keeps_code h.code)
      first | exact stack | exact code | exact live | exact fun _ _ => by rw [mem]

end Discv5.Step.ARM64
