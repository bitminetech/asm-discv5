import Models.Discv5IPFitsImage
import Requirements.Discv5IPLANX86_64
import Models.Discv5PrefixEqualX86_64Trace
import Reference.Discv5IPFits
import Proofs.Baseline

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

private def mem (base : GPR) (disp : Val) : Operand :=
  .mem {base := some base, disp}

private def signed32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

/-- Decode the instruction forms of the linked routing-policy helper. -/
def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 0x28), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x49 :: 0x89 :: 0xcc :: _ => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | 0x49 :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (mem .r15 0x8), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (mem .rsp 0x18) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x88 :: 0x08 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rax 0x808), 7⟩
  | 0x48 :: 0x0b :: 0x88 :: 0x10 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .or .q (.reg .rcx) (mem .rax 0x810), 7⟩
  | 0x0f :: 0x84 :: a :: b :: c :: d :: _ => some ⟨.jcc .e (signed32 a b c d), 6⟩
  | 0x48 :: 0x83 :: 0xb8 :: 0x28 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (mem .rax 0x828) (.imm 0x0), 8⟩
  | 0x75 :: delta :: _ => some ⟨.jcc .ne (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (signed32 a b c d)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ => some ⟨.jcc .ne (signed32 a b c d), 6⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (mem .rsp 0x18), 5⟩
  | 0x48 :: 0x8b :: 0x88 :: 0x18 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rax 0x818), 7⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x08 :: 0x04 :: _ => some ⟨.bin .cmp .q (mem .rbx 0x8) (.imm 0x4), 5⟩
  | 0x74 :: delta :: _ => some ⟨.jcc .e (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x8b :: 0x88 :: 0x20 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rax 0x820), 7⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (mem .rsp 0x10) (.reg .rcx), 5⟩
  | 0x4c :: 0x8d :: 0xa8 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .r13 {base := some .rax, disp := 0x830}, 7⟩
  | 0x41 :: 0xbe :: 0xba :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r14) (.imm 0x1ba), 6⟩
  | 0x48 :: 0xc7 :: 0x04 :: 0x24 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rsp 0) (.imm 0x0), 8⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rsp 0x8) (.imm 0x0), 9⟩
  | 0x41 :: 0x80 :: 0x7d :: 0x68 :: 0x00 :: _ => some ⟨.bin .cmp .b (mem .r13 0x68) (.imm 0x0), 5⟩
  | 0x4d :: 0x39 :: 0xe5 :: _ => some ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩
  | 0x49 :: 0x8b :: 0x45 :: 0x50 :: _ => some ⟨.mov .q (.reg .rax) (mem .r13 0x50), 4⟩
  | 0x48 :: 0x3b :: 0x43 :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .rax) (mem .rbx 0x8), 4⟩
  | 0x49 :: 0x8d :: 0x7d :: 0x58 :: _ => some ⟨.lea .q .rdi {base := some .r13, disp := 0x58}, 4⟩
  | 0x48 :: 0x8d :: 0x73 :: 0x10 :: _ => some ⟨.lea .q .rsi {base := some .rbx, disp := 0x10}, 4⟩
  | 0x48 :: 0x8b :: 0x54 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rdx) (mem .rsp 0x10), 5⟩
  | 0x49 :: 0x8d :: 0x7d :: 0x48 :: _ => some ⟨.lea .q .rdi {base := some .r13, disp := 0x48}, 4⟩
  | 0x48 :: 0xff :: 0x04 :: 0x24 :: _ => some ⟨.un .inc .q (mem .rsp 0), 4⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x45 :: 0x69 :: _ => some ⟨.movx .zero .d .b .rax (mem .r13 0x69), 5⟩
  | 0x48 :: 0x39 :: 0xe8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x48 :: 0xff :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.un .inc .q (mem .rsp 0x8), 5⟩
  | 0x49 :: 0x81 :: 0xc5 :: 0xc0 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r13) (.imm 0x1c0), 7⟩
  | 0x49 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .r14), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rsp 0x18), 5⟩
  | 0x48 :: 0x8b :: 0x91 :: 0x10 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rdx) (mem .rcx 0x810), 7⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x48 :: 0x39 :: 0x14 :: 0x24 :: _ => some ⟨.bin .cmp .q (mem .rsp 0) (.reg .rdx), 4⟩
  | 0x73 :: delta :: _ => some ⟨.jcc .ae (delta.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x8b :: 0x91 :: 0x08 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rdx) (mem .rcx 0x808), 7⟩
  | 0x48 :: 0x39 :: 0x54 :: 0x24 :: 0x08 :: _ => some ⟨.bin .cmp .q (mem .rsp 0x8) (.reg .rdx), 5⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 0x28), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 0x28), 4⟩,
   ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rax) (mem .r15 0x8), 4⟩,
   ⟨.mov .q (mem .rsp 0x18) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rcx) (mem .rax 0x808), 7⟩,
   ⟨.bin .or .q (.reg .rcx) (mem .rax 0x810), 7⟩,
   ⟨.jcc .e 237, 6⟩,
   ⟨.bin .cmp .q (mem .rax 0x828) (.imm 0x0), 8⟩,
   ⟨.jcc .ne 17, 2⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.call (.rel (-345)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 210, 6⟩,
   ⟨.mov .q (.reg .rax) (mem .rsp 0x18), 5⟩,
   ⟨.mov .q (.reg .rcx) (mem .rax 0x818), 7⟩,
   ⟨.bin .cmp .q (mem .rbx 0x8) (.imm 0x4), 5⟩,
   ⟨.jcc .e 7, 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .rax 0x820), 7⟩,
   ⟨.mov .q (mem .rsp 0x10) (.reg .rcx), 5⟩,
   ⟨.lea .q .r13 {base := some .rax, disp := 0x830}, 7⟩,
   ⟨.mov .d (.reg .r14) (.imm 0x1ba), 6⟩,
   ⟨.mov .q (mem .rsp 0) (.imm 0x0), 8⟩,
   ⟨.mov .q (mem .rsp 0x8) (.imm 0x0), 9⟩,
   ⟨.bin .cmp .b (mem .r13 0x68) (.imm 0x0), 5⟩,
   ⟨.jcc .e 86, 2⟩,
   ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩,
   ⟨.jcc .e 81, 2⟩,
   ⟨.mov .q (.reg .rax) (mem .r13 0x50), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (mem .rbx 0x8), 4⟩,
   ⟨.jcc .ne 71, 2⟩,
   ⟨.lea .q .rdi {base := some .r13, disp := 0x58}, 4⟩,
   ⟨.lea .q .rsi {base := some .rbx, disp := 0x10}, 4⟩,
   ⟨.mov .q (.reg .rdx) (mem .rsp 0x10), 5⟩,
   ⟨.call (.rel (-263)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 48, 2⟩,
   ⟨.mov .q (.reg .rax) (mem .rsp 0x18), 5⟩,
   ⟨.bin .cmp .q (mem .rax 0x828) (.imm 0x0), 8⟩,
   ⟨.jcc .ne 14, 2⟩,
   ⟨.lea .q .rdi {base := some .r13, disp := 0x48}, 4⟩,
   ⟨.call (.rel (-484)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 19, 2⟩,
   ⟨.un .inc .q (mem .rsp 0), 4⟩,
   ⟨.movx .zero .d .b .rax (mem .r13 0x69), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩,
   ⟨.jcc .ne 5, 2⟩,
   ⟨.un .inc .q (mem .rsp 0x8), 5⟩,
   ⟨.bin .add .q (.reg .r13) (.imm 0x1c0), 7⟩,
   ⟨.un .dec .q (.reg .r14), 3⟩,
   ⟨.jcc .ne (-105), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .rcx) (mem .rsp 0x18), 5⟩,
   ⟨.mov .q (.reg .rdx) (mem .rcx 0x810), 7⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 6, 2⟩,
   ⟨.bin .cmp .q (mem .rsp 0) (.reg .rdx), 4⟩,
   ⟨.jcc .ae 24, 2⟩,
   ⟨.mov .q (.reg .rdx) (mem .rcx 0x808), 7⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 7, 2⟩,
   ⟨.bin .cmp .q (mem .rsp 0x8) (.reg .rdx), 5⟩,
   ⟨.jcc .ae 5, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 0x28), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 30, 35, 42,
   49, 55, 63, 65, 68, 73, 76, 82, 87, 94, 99, 101, 108, 113, 120,
   126, 134, 143, 148, 150, 153, 155, 159, 163, 165, 169, 173, 178, 183, 186,
   188, 193, 201, 203, 207, 212, 215, 217, 221, 226, 229, 231, 236, 243, 246,
   248, 250, 255, 262, 265, 267, 271, 273, 280, 283, 285, 290, 292, 297, 301,
   303, 305, 307, 309, 310, 311]

abbrev Site := Fin 81

def sitePC (base : Val) (site : Site) : Val := base + BitVec.ofNat 64 offsets[site.val]!
def instructionAt (site : Site) : Instr := instructions[site.val]!

def codeBytes (m : Mem) (a : Val) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (m.read (a + BitVec.ofNat 64 i)))

def ImageLoaded (base : Val) (m : Mem) : Prop :=
  codeBytes m base Image.x86_64.length = Image.x86_64

def fetchCaller (base : Val) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((codeBytes s.mem base Image.x86_64.length).drop off) else none

def lanTarget (base : Val) : Val := base - 272#64
def prefixTarget (base : Val) : Val := base - 80#64

def fetch (base : Val) (s : Cpu) : Option Instr :=
  (fetchCaller base s).orElse fun _ =>
    (IPLAN.X86_64.fetch (lanTarget base) s).orElse fun _ =>
      Discv5.Model.PrefixEqual.X86_64.fetch (prefixTarget base) s

structure Access where
  pc : Val
  width : Nat
  read : Option (Val × Nat) := none
  write : Option (Val × Nat) := none
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .un .inc .q (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), some (ea.addr s next, 8)⟩
  | .mov .q (.reg _) (.mem ea) | .bin .or .q (.reg _) (.mem ea)
  | .bin .cmp .q (.reg _) (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) | .bin .cmp .b (.mem ea) (.imm _) =>
    ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

def returnPC (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

/-- The nested eight-byte CALL slot is within the 96-byte private frame below
the caller entry stack pointer. The caller's return slot is separate. -/
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 96#64, 96⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

def slots : Nat := 442
def stride : Nat := 448

def context (s : Cpu) : Val := s.regs.rdi + 8
def stateBase (s : Cpu) : Val := s.mem.readSize .q (context s)
def candidateBase (s : Cpu) : Val := s.regs.rsi
def tableBase (s : Cpu) : Val := stateBase s + 0x830
def slotBase (s : Cpu) (i : Nat) : Val := tableBase s + BitVec.ofNat 64 (i * stride)

def endpoint (m : Mem) (p : Val) : Endpoint :=
  ⟨m.readSize .q (p + 8), IPLAN.X86_64.endpointAddress m p⟩

def candidate (s : Cpu) : Endpoint := endpoint s.mem (candidateBase s)

def policy (s : Cpu) : Policy :=
  let p := stateBase s
  ⟨s.mem.readSize .q (p + 0x810), s.mem.readSize .q (p + 0x808), s.mem.readSize .q (p + 0x818),
    s.mem.readSize .q (p + 0x820), s.mem.readSize .q (p + 0x828) != 0⟩

def slot (s : Cpu) (i : Nat) : Slot :=
  let p := slotBase s i
  ⟨p, s.mem.read (p + 0x68) != 0, s.mem.read (p + 0x69), endpoint s.mem (p + 0x48)⟩

def result (s : Cpu) : Val :=
  reference (policy s) (candidate s) s.regs.rdx s.regs.rcx (List.ofFn (fun i : Fin slots => slot s i.val))

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def lanCode (s : Cpu) : Region := ⟨lanTarget s.rip, IPLAN.Image.x86_64.length⟩
def prefixCode (s : Cpu) : Region :=
  ⟨prefixTarget s.rip, Discv5.Model.PrefixEqual.Image.x86_64Bytes.length⟩

def contextLoan (s : Cpu) : Region := ⟨context s, 8⟩
def candidateLoan (s : Cpu) : Region := ⟨candidateBase s + 8, 24⟩
def policyLoan (s : Cpu) : Region := ⟨stateBase s + 0x808, 40⟩
def tableLoan (s : Cpu) : Region := ⟨tableBase s, slots * stride⟩

def codeLoans (s : Cpu) : List Region := [callerCode s, lanCode s, prefixCode s]
def inputLoans (s : Cpu) : List Region := [contextLoan s, candidateLoan s, policyLoan s, tableLoan s, returnSlot s]

structure Grants extends IPLAN.X86_64.Grants where
  writable : Val → Prop

/-- The loader supplies the linked placements and the trusted core caller
holds immutable code/input leases and the exclusive private stack. Canonical
address and permission proofs are explicit because x86 model memory is total. -/
structure Entry (grant : Grants) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  lanImage : IPLAN.X86_64.ImageLoaded (lanTarget s.rip) s.mem
  prefixImage : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixTarget s.rip) s.mem
  codeBelow : 272 ≤ s.rip.toNat
  codeValid : (callerCode s).Valid
  contextValid : s.regs.rdi.toNat + 16 ≤ 2^64
  candidateValid : (candidateBase s).toNat + 32 ≤ 2^64
  tableValid : (stateBase s).toNat + 0x830 + slots * stride ≤ 2^64
  candidateFamily : (candidate s).family = 4 ∨ (candidate s).family = 6
  prefixFits : (policy s).prefix (candidate s) ≤ 128
  stackLower : 96 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (returnPC s) = true
  returnExecutable : grant.executable (returnPC s)
  returnOutside : ∀ region ∈ codeLoans s, ¬region.Contains (returnPC s)
  distinctStack : ∀ region ∈ codeLoans s ++ inputLoans s, region.Disjoint (stack s)
  executable : ∀ region ∈ codeLoans s, ∀ a, region.Contains a → canonical a = true ∧ grant.executable a
  readable : ∀ region ∈ stack s :: inputLoans s, ∀ a, region.Contains a → canonical a = true ∧ grant.readable a
  writable : ∀ a, (stack s).Contains a → grant.writable a

inductive Replay (base stop : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {trace : List Access} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.IPFits.X86_64
