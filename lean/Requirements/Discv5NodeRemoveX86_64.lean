import Models.Discv5NodeRemoveX86_64

namespace Discv5.Requirements.NodeRemove.X86_64

open X86 Discv5.Baseline Discv5.Model.NodeRemove.X86_64
open Discv5.Reference.NodeCount (slots slotSize)
open Discv5.Reference.NodeRemove (stores Store)

structure Authority where
  read : Address → Prop
  write : Address → Prop
  exec : Address → Prop

def Grant (allowed : Address → Prop) (region : Region) : Prop :=
  ∀ a, region.Contains a → allowed a ∧ canonical a = true

def nodeIndex (s : Cpu) : Nat := ((removed s).toNat - (tableBase s).toNat) / slotSize

/-- The native memory model is total. The caller supplies external ordinary
RAM authorization with canonical 48-bit addresses, an exclusive table loan,
and shared stable reads for the pointer, time, and return fields. The caller
shall protect the unspecified volatile registers and flags. -/
structure Entry (a : Authority) (s : Cpu) : Prop where
  call : CallEntry s (nodeIndex s)
  codeExec : Grant a.exec (codeExtent s.rip)
  scratchRead : Grant a.read (scratchExtent s)
  tableRead : Grant a.read (tableExtent (tableBase s))
  tableWrite : Grant a.write (tableExtent (tableBase s))
  stackRead : Grant a.read (stackExtent s)
  stateOffsetValid : (s.mem.readSize .q (scratch s + 8#64)).toNat + 2096 < 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnExecutable : a.exec (continuation s)
  returnOutside : ∀ site : Fin 31, continuation s ≠ sitePC s.rip site

def referenceWrites (s : Cpu) : List Store := stores (inputData s) (tableBase s) (nodeIndex s) (currentTime s)

def Completed (s t : Cpu) (trace : List Observation) : Prop :=
  Replay s.rip s trace t ∧ t.rip = continuation s

inductive NativePrefix (initial : Cpu) : Nat → Cpu → Cpu → Prop
  | done (s : Cpu) : NativePrefix initial 0 s s
  | next {n : Nat} {s next final : Cpu} {op : Instr} (inside : s.rip ≠ continuation initial)
      (live : s.ms = none) (fetched : fetch initial.rip s = some op)
      (retired : next = step op s) (tail : NativePrefix initial n next final) :
    NativePrefix initial (n + 1) s final

def span (r : Region) (address : Address) (width : Nat) : Prop :=
  ∀ j < width, r.Contains (address + BitVec.ofNat 64 j)

def Allowed (a : Authority) (s : Cpu) : Access → Prop
  | .read addr width =>
      (width = 1 ∨ width = 8) ∧
      (span (scratchExtent s) addr width ∨ span (tableExtent (tableBase s)) addr width) ∧
      ∀ j < width, a.read (addr + BitVec.ofNat 64 j) ∧ canonical (addr + BitVec.ofNat 64 j) = true
  | .write addr width =>
      (width = 1 ∨ width = 8) ∧ span (tableExtent (tableBase s)) addr width ∧
      ∀ j < width, a.write (addr + BitVec.ofNat 64 j) ∧ canonical (addr + BitVec.ofNat 64 j) = true
  | .returnWord addr =>
      addr = s.regs.rsp ∧ ∀ j < 8, a.read (addr + BitVec.ofNat 64 j) ∧ canonical (addr + BitVec.ofNat 64 j) = true

def OutsideUnchanged (s t : Cpu) : Prop :=
  ∀ addr, ¬ (tableExtent (tableBase s)).Contains addr → t.mem.read addr = s.mem.read addr

/-- Addresses and the slot marker, bucket and unsigned age are public routing
metadata. The call time is disclosed by writing it to the promoted slot's
check field. Other table data, registers and flags remain private. -/
def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ scratch a = scratch b ∧ removed a = removed b ∧ tableBase a = tableBase b ∧
    continuation a = continuation b ∧ a.regs.rsp = b.regs.rsp ∧ ∀ i < slots, inputData a i = inputData b i

def LeaseAgreement (a b : Cpu) : Prop := PublicEq a b ∧ currentTime a = currentTime b
def DisclosedEq (a b : Cpu) : Prop := PublicEq a b ∧ referenceWrites a = referenceWrites b

/-- Physical timing is conditional on the platform realizing the costs of
each public instruction address and RAM access in a common public starting
environment. The model excludes speculative observations, value-dependent
hardware effects, asynchronous effects and peer-dependent contention. -/
structure PublicTiming where
  retire : Address → Nat
  access : Access → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, access) => model.retire pc + (access.map model.access).getD 0).sum

def admitted : Op → Bool
  | .movx .zero .d .b _ (.mem _) | .mov .b (.mem _) (.imm _) |
    .mov .q (.mem _) (.reg _) | .mov .q (.reg _) (.mem _) | .mov .q (.reg _) (.reg _) |
    .mov .d (.reg _) (.imm _) | .bin .add .q (.reg _) (.imm _) |
    .bin .xor .d (.reg _) (.reg _) | .bin .cmp .b (.mem _) (.imm _) |
    .bin .cmp .d (.reg _) (.imm _) | .bin .cmp .d (.reg _) (.reg _) |
    .bin .cmp .q (.reg _) (.mem _) | .bin .test .q (.reg _) (.reg _) |
    .un .dec .q (.reg _) | .jcc .e _ | .jcc .ne _ | .jcc .b _ | .ret => true
  | _ => false

def bound : Nat := 5 + 4 + slots * 14 + 8

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.NodeRemove.Image.x86_64Bytes
  reference := ∀ a s final trace, Entry a s → Completed s final trace →
    final.mem = (referenceWrites s).foldl applyStore s.mem
  abi := ∀ a s final trace, Entry a s → Completed s final trace →
    final.rip = continuation s ∧ Preserves s final ∧ final.regs.rsp = s.regs.rsp + 8#64
  memorySafety := ∀ a s, Entry a s →
    (∀ n reached, NativePrefix s n s reached →
      Preserves s reached ∧ reached.ms = none ∧ OutsideUnchanged s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ access ∈ trace.filterMap Prod.snd, Allowed a s access) ∧
      (∀ event ∈ trace, ∃ site : Fin 31, event.1 = sitePC s.rip site ∧
        span (codeExtent s.rip) event.1 (instructionAt site).len ∧
        ∀ j < (instructionAt site).len, a.exec (event.1 + BitVec.ofNat 64 j) ∧
          canonical (event.1 + BitVec.ofNat 64 j) = true))
  termination := ∀ a s, Entry a s →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ bound) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ bound)
  concurrency := ∀ a b s t sf tf x y, Entry a s → Entry b t → LeaseAgreement s t →
    Completed s sf x → Completed t tf y →
    x = y ∧ referenceWrites s = referenceWrites t ∧
      sf.mem = (referenceWrites s).foldl applyStore s.mem ∧
      tf.mem = (referenceWrites t).foldl applyStore t.mem
  publicTrace := ∀ a b s t sf tf x y, Entry a s → Entry b t → PublicEq s t →
    Completed s sf x → Completed t tf y → x = y
  disclosure := ∀ a b s t sf tf x y, Entry a s → Entry b t → DisclosedEq s t →
    Completed s sf x → Completed t tf y →
    x = y ∧ sf.mem = (referenceWrites s).foldl applyStore s.mem ∧
      tf.mem = (referenceWrites t).foldl applyStore t.mem
  timing := (∀ site : Fin 31, admitted (instructionAt site).op = true) ∧
    ∀ model a b s t sf tf x y, Entry a s → Entry b t → PublicEq s t →
      Completed s sf x → Completed t tf y → timingCost model x = timingCost model y
  effects := ∀ a s n t, Entry a s → NativePrefix s n s t →
    OutsideUnchanged s t ∧ Preserves s t

end Discv5.Requirements.NodeRemove.X86_64
