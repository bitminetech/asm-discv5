import Reference.Discv5ItemUIntEthLib
import Models.Discv5ItemUIntX86_64

namespace Discv5.ItemUInt.X86_64

open X86 Discv5.Baseline

structure Authority where
  readable : Address → Prop
  executable : Address → Prop

/-- The pinned x86 model uses total memory. The loader and parsed-item caller must
supply stable, canonical mapped ranges for exactly the accessed code and data. -/
structure Entry (a : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  codeCanonical : ∀ i < 73, canonical (s.rip + BitVec.ofNat 64 i) = true
  codeExecutable : ∀ addr, (code s).Contains addr → a.executable addr
  itemExtent : item s ≠ 0#64 → (descriptor s).Valid
  kindReadable : item s ≠ 0#64 → ∀ j < 8, a.readable (item s + BitVec.ofNat 64 j)
  lengthReadable : item s ≠ 0#64 → kind s = 1#64 → ∀ j < 8, a.readable (item s + 16#64 + BitVec.ofNat 64 j)
  offsetReadable : parsedBytes s → ∀ j < 8, a.readable (item s + 8#64 + BitVec.ofNat 64 j)
  payloadNoWrap : parsedBytes s → (length s).toNat > 0 →
    (scratch s).toNat + 9408 + (payloadOffset s).toNat + (length s).toNat ≤ 2^64
  dataReadable : parsedBytes s → ∀ i < (dataRegion s).size, a.readable (payloadAddress s + BitVec.ofNat 64 i)
  stackExtent : (returnSlot s).Valid
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  stackCanonical : canonical (s.regs.rsp + 8#64) = true
  returnOutside : ¬ (code s).Contains (continuation s)
  returnCanonical : canonical (continuation s) = true
  returnExecutable : a.executable (continuation s)

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Retires s.rip s trace t ∧ t.rip = continuation s ∧ ∀ ev ∈ trace, ev.ip ≠ continuation s

def Granted (a : Authority) (s : Cpu) (ev : Access) : Prop :=
  0 < ev.width ∧
    (∀ j < ev.width, (code s).Contains (ev.ip + BitVec.ofNat 64 j) ∧ a.executable (ev.ip + BitVec.ofNat 64 j)) ∧
    ∀ addr width, ev.read = some (addr,width) → ∀ j < width,
      a.readable (addr + BitVec.ofNat 64 j) ∧
        (((item s ≠ 0#64 ∧ (descriptor s).Contains (addr + BitVec.ofNat 64 j)) ∨
        (parsedBytes s ∧ (dataRegion s).Contains (addr + BitVec.ofNat 64 j))) ∨
        (returnSlot s).Contains (addr + BitVec.ofNat 64 j))

/-- The parsed message's accessed metadata and payload are public to this timing contract.
Code, scratch, item and continuation addresses are public. Physical timing additionally
requires public translation, cache, prediction and scheduling context, and a validated cost model. -/
def SamePublic (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b ∧
    scratch a = scratch b ∧ item a = item b ∧
    (item a ≠ 0#64 → kind a = kind b) ∧
    (item a ≠ 0#64 → kind a = 1#64 → length a = length b) ∧
    (parsedBytes a → payloadOffset a = payloadOffset b ∧ payload a = payload b)

def PeerWrites (s : Cpu) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬(code s).Contains w.1 ∧
    (item s ≠ 0#64 → ¬(descriptor s).Contains w.1) ∧
    (parsedBytes s → ¬(dataRegion s).Contains w.1) ∧ ¬(returnSlot s).Contains w.1

def applyWrites (m : Mem) (writes : List (Address × BitVec 8)) : Mem :=
  writes.foldl (fun mem change => mem.write change.1 change.2) m

def traceCost (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def LeafInstruction (i : Instr) : Prop :=
  match i.op with
  | .bin .xor .d (.reg .rdx _) (.reg .rdx _) | .bin .xor .d (.reg .rax _) (.reg .rax _) => True
  | .bin .test .q (.reg .rsi _) (.reg .rsi _) | .bin .test .q (.reg .rcx _) (.reg .rcx _) => True
  | .bin .cmp .q (.mem ea) (.imm _) => ea = {base := some .rsi}
  | .bin .cmp .b (.mem ea) (.imm _) => ea = {base := some .r8}
  | .bin .cmp .q (.reg .rcx _) (.imm _) => True
  | .mov .q (.reg .rcx _) (.mem ea) => ea = {base := some .rsi,disp := 16}
  | .mov .q (.reg .r8 _) (.mem ea) => ea = {base := some .rsi,disp := 8}
  | .movx .zero .d .b .r9 (.mem ea) => ea = {base := some .r8}
  | .lea .q .r8 _ | .jcc .e _ | .jcc .ne _ | .jcc .a _ | .ret => True
  | .shift .shl .q (.reg .rax _) (.imm8 8) | .bin .or .q (.reg .rax _) (.reg .r9 _) => True
  | .un .inc .q (.reg .r8 _) | .un .dec .q (.reg .rcx _) | .mov .d (.reg .rdx _) (.imm 1) => True
  | _ => False

def ethlibResult (s : Cpu) : Option (BitVec 64) :=
  ethlibReference (if item s = 0#64 then none else some ⟨kind s, length s, payload s⟩)

def requirements : Requirements where
  image := byteImage
  reference :=
    ∀ a s t trace, Entry a s → Completed s t trace →
      t.regs.rax = (ethlibResult s).getD 0 ∧ t.regs.rdx = (if (ethlibResult s).isSome then 1#64 else 0#64)
  abi :=
    ∀ a s t trace, Entry a s → Completed s t trace → t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ protectedState s = protectedState t
  memorySafety :=
    ∀ a s t trace, Entry a s → Completed s t trace → (∀ ev ∈ trace, Granted a s ev) ∧ t.mem = s.mem
  termination :=
    ∀ a s, Entry a s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 65 ∧
      ∀ other observations, Completed s other observations → other = t ∧ observations = trace
  concurrency :=
    (∀ a s t trace writes, Entry a s → Completed s t trace → PeerWrites s writes → ∀ ev ∈ trace,
      (∀ j < ev.width, ∀ w ∈ writes, ev.ip + BitVec.ofNat 64 j ≠ w.1) ∧
      (∀ addr n, ev.read = some (addr,n) → ∀ j < n, ∀ w ∈ writes, addr + BitVec.ofNat 64 j ≠ w.1)) ∧
    (∀ a s t trace writes, Entry a s → Completed s t trace → applyWrites t.mem writes = applyWrites s.mem writes)
  publicTrace :=
    ∀ a b s u t v left right, Entry a s → Entry b u → SamePublic s u →
      Completed s t left → Completed u v right → left = right
  disclosure :=
    ∀ a b s u t v left right, Entry a s → Entry b u → SamePublic s u →
      Completed s t left → Completed u v right →
      left = right ∧ t.rip = v.rip ∧ t.regs.rax = v.regs.rax ∧ t.regs.rdx = v.regs.rdx
  timing :=
    ∀ cost a b s u t v left right, Entry a s → Entry b u → SamePublic s u →
      Completed s t left → Completed u v right → traceCost cost left = traceCost cost right
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s t trace, Retires s.rip s trace t → protectedState s = protectedState t ∧ s.mem = t.mem)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.ItemUInt.X86_64
