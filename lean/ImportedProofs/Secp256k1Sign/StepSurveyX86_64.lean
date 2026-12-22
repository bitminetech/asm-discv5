import ImportedProofs.Secp256k1Sign.StepLeaveX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

def scratchBytes (s : Cpu) : Nat := (scratchSize (opened s)).toNat

/-- The first local holds the end pointer from range setup through the second pass.
    The adjacent local is the changing event count. -/
def ScanningBytes (P : Word → Prop) (s : Cpu) (q : Word) :=
  P q ∨ Within (scanning s).regs.rsp 8 q

structure Survey (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) (i : Input) : Prop where
  run : PreflightRun l A base s i.events i.count t
  verdict : CapacityExit t base i.check
  stack : t.regs.rsp = s.regs.rsp - 72
  code : Installed l A.executable base t
  live : t.ms = none
  saved : Stable P (opened s) t
  checked : 65536 ≤ i.scratch → ScanFrame (ScanningBytes P s) (scanning s) t

structure SurveyAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s : Cpu) (i : Input) : Prop where
  size : scratchBytes s = i.scratch
  scan : 65536 ≤ i.scratch → ScanInputs (ScanningBytes P s) l A base s i.events i.count i.capacity
  locals : ∀ q, P q → ∀ k < 8,
    q ≠ (testedScratch s).regs.rsp + BitVec.ofNat 64 k ∧
    q ≠ (testedScratch s).regs.rsp + 8 + BitVec.ofNat 64 k

theorem Begin.test_frame (h : Begin l A base s) :
    (testedScratch s).regs.rsp = s.regs.rsp - 72 ∧
    (testedScratch s).mem = (opened s).mem := by
  have f : Opened s (opened s) := open_frame s h.live
  have ip : (opened s).rip = base+34 := f.pc.trans (by rw [h.pc])
  obtain ⟨_,regs,mem,_⟩ := scratch_effect _ base ip f.live h.bad
  exact ⟨(congrArg (fun r => r.rsp) regs).trans f.stack,mem⟩

theorem Begin.scan_frame (h : Begin l A base s)
    (g : SurveyAccess P l A base s i) (_space : 65536 ≤ i.scratch) :
    (scanning s).regs.rsp = s.regs.rsp - 72 ∧ Stable P (opened s) (scanning s) := by
  obtain ⟨stack,mem⟩ := h.test_frame
  have r : Range (testedScratch s) (scanning s) := range_effect _ h.fetch.2.2.2.1
  refine ⟨?_,?_⟩
  · rw [r.args]
    exact stack
  · intro q hit
    rw [r.memory,← mem]
    unfold locals
    refine (Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (fun k hk => (g.locals q hit k hk).2)).trans ?_
    exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (fun k hk => (g.locals q hit k hk).1)

theorem Begin.survey (h : Begin l A base s)
    (g : SurveyAccess P l A base s i) :
    ∃ t, Survey P l A base s t i := by
  have size : (scratchSize (opened s)).toNat = i.scratch := g.size
  obtain ⟨t,run,exit,kept⟩ := h.checked (fun space => g.scan (by rwa [← size]))
  rw [size,← Input.check] at exit
  rw [size] at kept
  refine ⟨t,run,exit,?_,?_,?_,?_,kept⟩
  all_goals
    by_cases room : 65536 ≤ i.scratch
    · have space : 65536 ≤ (scratchSize (opened s)).toNat := by rwa [size]
      have f := kept room
      obtain ⟨stack,mem⟩ := h.scan_frame g room
      have access := g.scan room
      obtain ⟨_,_,_,code⟩ := h.ready space access.data access.stream
      first
      | exact f.stack.trans stack
      | exact mem.trans (fun q hq => f.memory q (.inl hq))
      | exact f.live
      | exact code.retained f.memory access.text
    · have small : (scratchSize (opened s)).toNat < 65536 := by rw [size];omega
      obtain ⟨_,path⟩ := run
      rw [if_pos small] at path
      subst t
      obtain ⟨stack,mem⟩ := h.test_frame
      obtain ⟨_,_,_,live,code⟩ := h.fetch
      first | exact stack | exact code | exact live | exact fun _ _ => by rw [mem]

end Discv5.Step.X86_64
