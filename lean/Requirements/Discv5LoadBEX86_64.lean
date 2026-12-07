import Models.Discv5LoadBEX86_64
import Reference.Discv5LoadBE
import Proofs.Baseline

namespace Discv5.LoadBE.X86_64

open X86 Discv5.Baseline

def borrowed (s : Cpu) (n : Nat) : Region := ⟨s.regs.rdi, n⟩
def code (s : Cpu) : Region := ⟨s.rip, byteImage.length⟩
def returnWord (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

/-- The pinned x86 model represents memory as total. The external platform establishes the
mapped executable and readable byte permissions in this profile, including canonical addresses. -/
structure Authority where
  readable : Address → Prop
  executable : Address → Prop

/-- SysV AMD64 callable leaf. The loader supplies the exact executable image. The caller
supplies the byte loan, stack return word and aligned stack, and the continuation lies
outside the symbol. Loans and executable mappings must stay valid for the call's duration.
The implementation has no stack allocation or writes. -/
structure Entry (authority : Authority) (s : Cpu) (n : Nat) : Prop where
  running : s.ms = none
  size : n ≤ 8
  count : s.regs.rsi = BitVec.ofNat 64 n
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  inputExtent : (borrowed s n).Valid
  stackExtent : (returnWord s).Valid
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8) = true
  exitTarget : canonical (s.rip + 25#64) = true
  loopTarget : canonical (s.rip + 2#64) = true
  returnTarget : canonical (continuation s) = true
  executable : ∀ addr, (code s).Contains addr → authority.executable addr
  inputReadable : ∀ addr, (borrowed s n).Contains addr → authority.readable addr
  stackReadable : ∀ addr, (returnWord s).Contains addr → authority.readable addr
  returnsOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : authority.executable (continuation s)

def Completed (initial final : Cpu) (trace : List Access) : Prop :=
  Retires initial.rip initial trace final ∧ final.rip = continuation initial ∧
    ∀ a ∈ trace, a.1 ≠ continuation initial

def instructionSites : List (Nat × Instr) := offsets.zip instructions

def FetchGrant (authority : Authority) (initial : Cpu) (ip : Address) : Prop :=
  ∃ (site : Nat × Instr), site ∈ instructionSites ∧
    ip = initial.rip + BitVec.ofNat 64 site.1 ∧
    ∀ i < site.2.len, (code initial).Contains (ip + BitVec.ofNat 64 i) ∧
      authority.executable (ip + BitVec.ofNat 64 i)

def DataGrant (authority : Authority) (initial : Cpu) (n : Nat) (address : Address) (width : Nat) : Prop :=
  (width = 1 ∧ (borrowed initial n).Contains address ∧ authority.readable address) ∨
    (width = 8 ∧ address = initial.regs.rsp ∧
      ∀ i < 8, (returnWord initial).Contains (address + BitVec.ofNat 64 i) ∧
        authority.readable (address + BitVec.ofNat 64 i))

def Granted (authority : Authority) (initial : Cpu) (n : Nat) (event : Access) : Prop :=
  FetchGrant authority initial event.1 ∧
    ∀ address width, event.2 = some (address, width) → DataGrant authority initial n address width

def StableLoan (initial : Cpu) (n : Nat) (other : Mem) : Prop :=
  ∀ address, (code initial).Contains address ∨ (borrowed initial n).Contains address ∨
      (returnWord initial).Contains address →
    other.read address = initial.mem.read address

def PeerWrites (initial : Cpu) (n : Nat) (writes : List Address) : Prop :=
  ∀ address ∈ writes, ¬ (code initial).Contains address ∧
    ¬ (borrowed initial n).Contains address ∧ ¬ (returnWord initial).Contains address

/-- The code, pointer, length, RSP and caller continuation are public. The input may be secret,
but its full value (up to eight bytes) is authorized to be returned to the calling code.
The caller controls preparation, invocation timing, and further publication.
Undefined arithmetic flags use the ISA oracle and are ABI-clobbered. The direction flag is kept. -/
def SamePublic (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rdi = b.regs.rdi ∧ a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b

def payload (s : Cpu) (n : Nat) : List UInt8 := inputBytes s.mem s.regs.rdi n

def LeafInstruction (i : Instr) : Prop :=
  match i.op with
  | .bin .xor .d (.reg .rax _) (.reg .rax _) => True
  | .bin .test .q (.reg .rsi _) (.reg .rsi _) => True
  | .jcc .e _ => True
  | .shift .shl .q (.reg .rax _) (.imm8 _) => True
  | .movx .zero .d .b .rcx (.mem address) => address = { base := some .rdi }
  | .bin .or .q (.reg .rax _) (.reg .rcx _) => True
  | .un .inc .q (.reg .rdi _) => True
  | .un .dec .q (.reg .rsi _) => True
  | .jmp (.rel _) => True
  | .ret => True
  | _ => False

/-- The architecture trace admits a public cost per instruction-fetch and optional memory
observation. Physical timing additionally needs substantiation that these integer operations
and byte loads have no secret-operand latency on the target, that memory timing depends only
on public addresses and context, and that scheduling is public. The zero test uses public RSI;
the return word is public. No hardware timing extension is assumed or established here. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat :=
  (trace.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := byteImage
  reference :=
    ∀ authority s n final trace, Entry authority s n → Completed s final trace →
      final.regs.rax.toNat = reference (payload s n) ∧ ScratchResult s final n (payload s n)
  abi :=
    ∀ authority s n final trace, Entry authority s n → Completed s final trace →
      final.rip = continuation s ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ Returns s final
  memorySafety :=
    ∀ authority s n final trace, Entry authority s n → Completed s final trace →
      (∀ a ∈ trace, Granted authority s n a) ∧ final.mem = s.mem
  termination :=
    ∀ authority s n, Entry authority s n →
      ∃ final trace, Completed s final trace ∧ trace.length = 8 * n + 4 ∧ trace.length ≤ 68 ∧
        (∀ other otherTrace, Completed s other otherTrace → other = final ∧ otherTrace = trace)
  concurrency :=
    (∀ authority s n final trace writes, Entry authority s n → Completed s final trace →
      PeerWrites s n writes →
      ∀ a ∈ trace, (∀ site : Nat × Instr, site ∈ instructionSites →
          a.1 = s.rip + BitVec.ofNat 64 site.1 →
          ∀ j < site.2.len, a.1 + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ address width, a.2 = some (address, width) →
          ∀ j < width, address + BitVec.ofNat 64 j ∉ writes)) ∧
    (∀ authority s n other final trace, Entry authority s n → StableLoan s n other →
      Completed s final trace →
      ∃ otherFinal, Completed {s with mem := other} otherFinal trace ∧
        otherFinal.regs.rax = final.regs.rax ∧ otherFinal.mem = other)
  publicTrace :=
    ∀ leftAuthority rightAuthority a b n af bf ta tb,
      Entry leftAuthority a n → Entry rightAuthority b n → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ leftAuthority rightAuthority a b n af bf ta tb,
      Entry leftAuthority a n → Entry rightAuthority b n → SamePublic a b → payload a n = payload b n →
      Completed a af ta → Completed b bf tb →
      af.regs.rax = bf.regs.rax ∧ af.regs.rsi = bf.regs.rsi ∧ af.regs.rdi = bf.regs.rdi ∧
      (if n = 0 then af.regs.rcx = a.regs.rcx ∧ bf.regs.rcx = b.regs.rcx else af.regs.rcx = bf.regs.rcx) ∧
      af.rip = bf.rip ∧ ta = tb ∧ { af.flags with af := false } = { bf.flags with af := false }
  timing :=
    ∀ (latency : Access → Nat) leftAuthority rightAuthority a b n af bf ta tb,
      Entry leftAuthority a n → Entry rightAuthority b n → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost latency ta = traceCost latency tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s middle headTrace, Retires s.rip s headTrace middle → middle.mem = s.mem) ∧
    (∀ authority s n final trace, Entry authority s n → Completed s final trace → Returns s final)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LoadBE.X86_64
