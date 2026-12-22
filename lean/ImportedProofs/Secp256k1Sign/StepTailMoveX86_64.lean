import ImportedProofs.Secp256k1Sign.StepAgendaX86_64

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

open Crypto.Poly1305.X86_64 (move move_effect)
def tailEdge (wake : Bool) : Edge := if wake then .wakeup else .timers

def beforeTail (wake : Bool) : Nat := if wake then 700 else 692

def tailMove : List Instr :=
  [move .rdi .r13]

def placed (s : Cpu) := execute tailMove s

theorem tail_fragment (l : LinkLayout) (wake : Bool)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail wake)) :
    Fragment l base s tailMove := by
  apply Fragment.atOffset (beforeTail wake) _ _ (by decide +kernel) pc
  have all : (located (beforeTail wake) tailMove).all
      (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases wake <;> cases l <;> decide +kernel
  exact fun p h => of_decide_eq_true (List.all_eq_true.mp all p h)

theorem placed_effect (s : Cpu) (live : s.ms = none) :
    placed s =
      {s with regs := s.regs.set .rdi s.regs.r13, rip := s.rip + 3} := by
  simp only [placed,tailMove,execute,List.foldl_cons,List.foldl_nil,move_effect s .rdi .r13 live]
  rfl

def Moved (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) :=
  Run l A.executable base s tailMove (placed s) ∧ (∃ events, Replay A s tailMove events (placed s))

theorem placed_run (wake : Bool)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail wake))
    (code : Installed l A.executable base s) (live : s.ms = none)
    (sep : ∀ q, A.executable q → ¬A.writable q) :
    Moved l A base s ∧ Installed l A.executable base (placed s) := by
  have path := tail_fragment l wake pc
  have ok : (placed s).ms = none := by rw [placed_effect s live];exact live
  have ran : Run l A.executable base s tailMove (placed s) := ⟨code,path ok,rfl⟩
  obtain ⟨tr,loaded⟩ := ran.replay A rfl sep (by
    simp [tailMove,move,DataGrants,Crypto.Poly1305.X86_64.localAccesses]
    exact ⟨[],rfl,by simp⟩)
  exact ⟨⟨ran,tr⟩,loaded⟩

end Discv5.Step.X86_64
