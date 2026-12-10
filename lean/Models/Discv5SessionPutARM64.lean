import Models.Discv5SessionPutImage
import Models.Discv5SessionFindARM64

namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def instructions : List Instr := Image.arm64Words.map (fun word => (decode word).getD default)
abbrev Site := Fin 60

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def findTarget (base : Address) : Address := base - 176#64
def copyTarget (base : Address) : Address := base - 6960#64
def program (base : Address) : Program := Program.ofWords base Image.arm64Words

def ImageLoaded (base : Address) (mem : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat % 4 = 0 ∧ mem.canExec pc 4 = true ∧ mem.read32 pc = Image.arm64Words[i.val]!

abbrev Access := Discv5.SessionFind.ARM64.Access

/-- Include scalar stores of every width in addition to session-find accesses. -/
def observe (s : State) (i : Instr) : Access :=
  match i with
  | .str size _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => Discv5.SessionFind.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.SessionPut.ARM64
