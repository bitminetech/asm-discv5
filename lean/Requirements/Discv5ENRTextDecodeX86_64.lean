import Proofs.Discv5ENRTextDecodeX86_64Memory

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Retires s.rip s trace t ∧ t.rip = continuation s ∧ ∀ ev ∈ trace, ev.pc ≠ continuation s

def Granted (s : Cpu) (ev : Access) : Prop :=
  span (code s) ev.pc ev.length ∧
    (∀ addr n, ev.read = some (addr,n) → span (textRegion s) addr n ∨
      span (recordRegion s) addr n ∨ span (stackExtent s) addr n) ∧
    (∀ addr n value, ev.write = some (addr,n,value) →
      span (recordRegion s) addr n ∨ span (stackFrame s) addr n)

def PeerWrites (s : Cpu) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬(code s).Contains w.1 ∧ ¬(textRegion s).Contains w.1 ∧
    ¬(recordRegion s).Contains w.1 ∧ ¬(stackExtent s).Contains w.1

def InOutput (s : Cpu) (addr : Address) : Prop :=
  (recordRegion s).Contains addr ∨ (stackFrame s).Contains addr

structure PublicAccess where
  pc : Address
  length : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)

def publicAccess (e : Access) : PublicAccess :=
  ⟨e.pc,e.length,e.read,e.write.map (fun (p,n,_) => (p,n))⟩

/-- The ENR input bytes, ByteList metadata used by the decoder, pointers, and
continuation are public. Spill values from saved GPRs are excluded from the
observations. Physical timing is represented by a public event-cost model for
a fixed translation, cache, predictor, and scheduling context. -/
def SamePublic (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b ∧
    text a = text b ∧ record a = record b ∧ offset a = offset b ∧ count a = count b ∧
    size a = size b ∧ inputBytes a = inputBytes b

def traceCost (cost : PublicAccess → Nat) (trace : List Access) : Nat :=
  (trace.map (fun event => cost (publicAccess event))).sum

def LeafInstruction (i : Instr) : Bool :=
  match i.op with
  | .nop none | .mov _ _ _ | .movx .zero .d .b _ _ | .lea _ _ _ |
    .bin .add _ _ _ | .bin .sub _ _ _ | .bin .cmp _ _ _ |
    .bin .or _ _ _ | .bin .and _ _ _ | .bin .xor _ _ _ | .bin .test _ _ _ |
    .un .inc .q _ | .un .dec .q _ | .shift .shr .q _ _ | .shift .shl .q _ _ |
    .jcc _ _ | .jmp (.rel _) | .push .q (.reg _) | .pop .q (.reg _) | .ret => True
  | _ => False

def requirements : Requirements where
  image := byteImage
  reference := ∀ s t trace, Entry s → Completed s t trace →
    t.regs.rax = (result s).status ∧ t.mem = returnedMemory s
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp+8#64 ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ protectedEnvironment t = protectedEnvironment s
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ ev ∈ trace, Granted s ev) ∧ (∀ a, ¬InOutput s a → t.mem.read a = s.mem.read a)
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 80+50*(count s).toNat ∧
    ∀ other events, Completed s other events → other = t
  concurrency := ∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes → ∀ ev ∈ trace,
    (∀ j < ev.length, ∀ w ∈ writes, ev.pc+BitVec.ofNat 64 j ≠ w.1) ∧
    (∀ a n, ev.read = some (a,n) → ∀ j < n, ∀ w ∈ writes, a+BitVec.ofNat 64 j ≠ w.1) ∧
    (∀ a n value, ev.write = some (a,n,value) → ∀ j < n, ∀ w ∈ writes, a+BitVec.ofNat 64 j ≠ w.1)
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
    Completed a af ta → Completed b bf tb → ta.map publicAccess = tb.map publicAccess
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
    Completed a af ta → Completed b bf tb →
      ta.map publicAccess = tb.map publicAccess ∧ af.rip = bf.rip ∧ af.regs.rax = bf.regs.rax ∧ result a = result b
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → SamePublic a b →
    Completed a af ta → Completed b bf tb → traceCost cost ta = traceCost cost tb
  effects := (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s t trace, Retires s.rip s trace t → protectedEnvironment t = protectedEnvironment s)

abbrev EqualStatement := Equal requirements

end Discv5.ENRTextDecode.X86_64
