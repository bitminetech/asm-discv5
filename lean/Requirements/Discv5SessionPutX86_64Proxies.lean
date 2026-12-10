import Requirements.Discv5SessionPutX86_64View

/-! Pure caller-entry state projections for checked child contracts. -/
namespace Discv5.SessionPut.ExpectedX86_64
open X86 Discv5.Baseline Discv5.SessionPut.X86_64

def spillRegister : Nat → GPR
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | _ => .r15

def spillAddress (s : Cpu) (n : Nat) : Address := s.regs.rsp - BitVec.ofNat 64 (8 * n)

def spills (s : Cpu) : Nat → Mem
  | 0 => s.mem
  | n + 1 => (spills s n).writeSize .q (spillAddress s (n + 1)) (s.regs.get (spillRegister n))

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]!}

def prepared (base : Address) (s : Cpu) : Cpu :=
  let s7 : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    flags := Flags.sub .q s.regs.rsp 8#64 s.flags
    rip := sitePC base (7 : Site)}
  let s8 : Cpu := {s7 with regs := s7.regs.set .r15 (s7.regs.get .rdi), rip := sitePC base (8 : Site)}
  let s9 : Cpu := {s8 with regs := s8.regs.set .rbx (s8.regs.get .rsi), rip := sitePC base (9 : Site)}
  let s10 : Cpu := {s9 with regs := s9.regs.set .rbp (s9.regs.get .rdx), rip := sitePC base (10 : Site)}
  let s11 : Cpu := {s10 with regs := s10.regs.set .r12 (s10.regs.get .rcx), rip := sitePC base (11 : Site)}
  {s11 with regs := s11.regs.set .r13 (s11.regs.get .r8), rip := sitePC base (12 : Site)}

def enteredFind (base : Address) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (sitePC base (13 : Site))
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    rip := findTarget base}

def findInput (s : Cpu) : Cpu := enteredFind s.rip (prepared s.rip (afterPush s 6))

def firstCopyReady (base : Address) (s : Cpu) : Cpu :=
  let a := {s with regs := s.regs.set .rdi s.regs.r14, rip := sitePC base (30 : Site)}
  let b := {a with regs := a.regs.set .rsi a.regs.rbx, rip := sitePC base (31 : Site)}
  {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (32 : Site)}

def firstCopyInput (base : Address) (s : Cpu) : Cpu :=
  let ready := firstCopyReady base s
  {ready with
    mem := ready.mem.writeSize .q (ready.regs.rsp - 8#64) (sitePC base (33 : Site)),
    regs := ready.regs.set .rsp (ready.regs.rsp - 8#64), rip := copyTarget base}

def secondCopyReady (base : Address) (s : Cpu) : Cpu :=
  let a := {s with regs := s.regs.set .rdi (s.regs.r14 + 32#64), rip := sitePC base (34 : Site)}
  let b := {a with regs := a.regs.set .rsi a.regs.rbp, rip := sitePC base (35 : Site)}
  {b with regs := b.regs.set .rdx 32#64, rip := sitePC base (36 : Site)}

def secondCopyInput (base : Address) (s : Cpu) : Cpu :=
  let ready := secondCopyReady base s
  {ready with
    mem := ready.mem.writeSize .q (ready.regs.rsp - 8#64) (sitePC base (37 : Site)),
    regs := ready.regs.set .rsp (ready.regs.rsp - 8#64), rip := copyTarget base}

def selectionProxy (base : Address) (s : Cpu) (selected : Address) : Cpu :=
  let original := findInput s
  {original with
    regs := (original.regs.set .rsp (original.regs.rsp + 8#64)).set .r14 selected
    rip := sitePC base (29 : Site)}

end Discv5.SessionPut.ExpectedX86_64
