import Models.Discv5CloserX86_64
import Proofs.Baseline
import Reference.Discv5Closer

namespace Discv5.Model.Closer.X86_64

open X86 Discv5.Baseline

def siteAt (off : Nat) : Option (Fin 18) :=
  (List.finRange 18).find? (fun site => offsets[site.val]! == off)

def instructionAt (site : Fin 18) : Instr := instructions[site.val]!
def sitePC (base : Address) (site : Fin 18) : Address := base + BitVec.ofNat 64 offsets[site.val]!

def codeBytes (m : Mem) (address : Address) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (address + BitVec.ofNat 64 i)))

def siteBytes (site : Fin 18) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take (instructionAt site).len

def ImageLoaded (base : Address) (m : Mem) : Prop :=
  ∀ site, codeBytes m (sitePC base site) (instructionAt site).len = siteBytes site

def fetch (base : Address) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip (instructionAt site).len)

def offset (i : Nat) : Address := BitVec.ofNat 64 (8 * i)

def word (m : Mem) (base : Address) (i : Nat) : BitVec 64 :=
  Value.bswap .q (m.readSize .q (base + offset i))

inductive DataRead where
  | inputWord (address : Address)
  | returnWord (address : Address)
  deriving DecidableEq

abbrev Observation := Address × Option DataRead

def observe (instruction : Instr) (s : Cpu) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  (s.rip, match instruction.op with
    | .mov .q (.reg _) (.mem ea) => some (.inputWord (ea.addr s next))
    | .ret => some (.returnWord s.regs.rsp)
    | _ => none)

def keptRegs (r : Regs) : Regs := { r with rax := 0, rcx := 0, r8 := 0, r9 := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with
    regs := keptRegs s.regs
    rip := 0
    flags := { df := s.flags.df }
    oracle := { s.oracle with cursor := 0 } }

def Preserves (s next : Cpu) : Prop := protectedState next = protectedState s

inductive Replay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {tail : List Observation} (site : Fin 18)
      (here : s.rip = sitePC base site) (live : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (rest : Replay base (step (instructionAt site) s) tail final) :
    Replay base s (observe (instructionAt site) s :: tail) final

def scanTrace (base a b target : Address) (i : Nat) : List Observation :=
  [(base + 2, some (.inputWord (a + offset i))), (base + 6, some (.inputWord (b + offset i))),
   (base + 10, some (.inputWord (target + offset i))), (base + 14, none), (base + 17, none),
   (base + 20, none), (base + 23, none), (base + 26, none), (base + 29, none)]

def advanceTrace (base : Address) : List Observation :=
  [(base + 31, none), (base + 35, none), (base + 39, none)]

def equalTrace (base stack : Address) : List Observation :=
  [(base + 41, none), (base + 43, some (.returnWord stack))]

def unequalTrace (base stack : Address) : List Observation :=
  [(base + 44, none), (base + 47, none), (base + 50, some (.returnWord stack))]

def loopTrace (base a b target stack : Address) (l r : Nat → BitVec 64) :
    Nat → Nat → List Observation
  | _, 0 => equalTrace base stack
  | i, n + 1 => scanTrace base a b target i ++
    if l i = r i then advanceTrace base ++ loopTrace base a b target stack l r (i + 1) n
    else unequalTrace base stack

def callTrace (base a b target stack : Address) (memory : Mem) : List Observation :=
  (base, none) :: loopTrace base a b target stack (word memory a) (word memory b) 0 4

end Discv5.Model.Closer.X86_64
