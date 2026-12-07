import Models.Discv5RLPBytesX86_64

namespace Discv5.RLPBytes.X86_64

open X86 Discv5.Baseline

/-- The pinned ISA model uses total memory. The OS and caller supply these stable byte
permissions for the code, the exclusive output, and the readable return slot. -/
structure Authority where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

structure Entry (authority : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  inputExtent : (input s).Valid
  outputExtent : (output s).Valid
  pointerNoWrap : (output s).base.toNat + (output s).size < 2^64
  stackExtent : (returnSlot s).Valid
  codeSeparate : (code s).Disjoint (output s)
  inputSeparate : (input s).Disjoint (output s)
  stackSeparate : (returnSlot s).Disjoint (output s)
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  codeCanonical : ∀ off < 109, canonical (s.rip + BitVec.ofNat 64 off) = true
  returnTarget : canonical (continuation s) = true
  codeExecutable : ∀ addr, (code s).Contains addr → authority.executable addr
  outputWritable : ∀ addr, (output s).Contains addr → authority.writable addr
  inputReadable : ∀ addr, (input s).Contains addr → authority.readable addr
  stackReadable : ∀ addr, (returnSlot s).Contains addr → authority.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : authority.executable (continuation s)

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Retires s.rip s trace t ∧ t.rip = continuation s ∧ ∀ ev ∈ trace, ev.ip ≠ continuation s

def Granted (authority : Authority) (s : Cpu) (ev : Access) : Prop :=
  0 < ev.width ∧
    (∀ j < ev.width, (code s).Contains (ev.ip + BitVec.ofNat 64 j) ∧
      authority.executable (ev.ip + BitVec.ofNat 64 j)) ∧
    (∀ addr n, ev.read = some (addr,n) → ∀ j < n,
      ((input s).Contains (addr + BitVec.ofNat 64 j) ∨ (returnSlot s).Contains (addr + BitVec.ofNat 64 j)) ∧
        authority.readable (addr + BitVec.ofNat 64 j)) ∧
    (∀ addr byte, ev.write = some (addr, byte) → (output s).Contains addr ∧ authority.writable addr)

/-- The caller exposes the length and the input bytes through the canonical encoding.
All source, output, return, code and stack addresses are public. -/
def SamePublic (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ dst a = dst b ∧ src a = src b ∧ length a = length b ∧ dataBytes a = dataBytes b ∧
    a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b

def PeerWrites (s : Cpu) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬ (code s).Contains w.1 ∧ ¬ (output s).Contains w.1 ∧ ¬ (returnSlot s).Contains w.1 ∧ ¬ (input s).Contains w.1

def applyWrites (m : Mem) (writes : List (Address × BitVec 8)) : Mem :=
  writes.foldl (fun memory change => memory.write change.1 change.2) m

/-- Both the length operand of BSR and the shift counts are public. An architectural timing
cost may depend on the fetched instruction and public accessed addresses and store data.
A physical claim also requires public memory and scheduling context and deployment evidence
that unrelated secret state cannot influence instruction, load or store latency. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def LeafInstruction (i : Instr) : Prop :=
  match i.op with
  | .bin .cmp .q (.reg .rdx _) (.imm _) | .bin .cmp .d (.reg .rax _) (.imm _) => True
  | .jcc .ae _ | .jcc .ne _ | .jcc .a _ | .jmp (.rel _) | .ret => True
  | .movx .zero .d .b .rax (.mem ea) => ea = {base := some .rsi}
  | .repstrop .rep .movs .b => True
  | .mov .b (.mem ea) (.reg .rsi _) | .mov .b (.mem ea) (.reg .rax _) |
      .mov .b (.mem ea) (.imm _) => ea = {base := some .rdi}
  | .lea .q _ _ | .lea .d _ _ => True
  | .bitcnt .bsr .q .rcx (.reg .rdx _) => True
  | .shift .shr .q (.reg .r8 _) (.imm8 _) => True
  | .shift .shr .q (.reg .rax _) .cl => True
  | .un .inc .q (.reg .rdi _) => True
  | .bin .sub .q (.reg .rcx _) (.imm _) => True
  | .bin .test .q (.reg .rcx _) (.reg .rcx _) => True
  | .mov .q (.reg .rax _) (.reg .rdx _) | .mov .q (.reg .rax _) (.reg .rdi _) |
    .mov .q (.reg .rcx _) (.reg .rdx _) | .mov .q (.reg .rsi _) (.reg .r9 _) |
    .mov .q (.reg .r9 _) (.reg .rsi _) => True
  | _ => False

def requirements : Discv5.Baseline.Requirements where
  image := byteImage
  reference :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      ∃ bytes, ethlibEncode (dataBytes s) = .ok bytes ∧
        t.mem = writeBytes s.mem (output s).base bytes ∧
        t.regs.rax = (output s).base + BitVec.ofNat 64 bytes.length
  abi :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
        protectedState s = protectedState t
  memorySafety :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      (∀ ev ∈ trace, Granted authority s ev) ∧ ∀ addr, ¬(output s).Contains addr → t.mem.read addr = s.mem.read addr
  termination :=
    ∀ authority s, Entry authority s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 76 + (length s).toNat ∧
      ∀ other observations, Completed s other observations → other = t ∧ observations = trace
  concurrency :=
    (∀ authority s t trace writes, Entry authority s → Completed s t trace → PeerWrites s writes →
      ∀ ev ∈ trace,
        (∀ j < ev.width, ∀ w ∈ writes, ev.ip + BitVec.ofNat 64 j ≠ w.1) ∧
        (∀ addr n, ev.read = some (addr,n) → ∀ j < n, ∀ w ∈ writes, addr + BitVec.ofNat 64 j ≠ w.1) ∧
        (∀ addr byte, ev.write = some (addr, byte) → ∀ w ∈ writes, addr ≠ w.1)) ∧
    (∀ authority s t trace writes, Entry authority s → Completed s t trace → PeerWrites s writes →
      ∀ addr, (writeBytes (applyWrites s.mem writes) (output s).base (result s)).read addr =
        (applyWrites t.mem writes).read addr)
  publicTrace :=
    ∀ authA authB a b af bf ta tb, Entry authA a → Entry authB b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ authA authB a b af bf ta tb, Entry authA a → Entry authB b → SamePublic a b →
      Completed a af ta → Completed b bf tb →
        ta = tb ∧ af.regs.rax = bf.regs.rax ∧ af.rip = bf.rip ∧
        ∀ i < (output a).size, af.mem.read (a.regs.rdi + BitVec.ofNat 64 i) =
          bf.mem.read (b.regs.rdi + BitVec.ofNat 64 i)
  timing :=
    ∀ cost authA authB a b af bf ta tb, Entry authA a → Entry authB b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost cost ta = traceCost cost tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s t trace, Retires s.rip s trace t → protectedState s = protectedState t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.RLPBytes.X86_64
