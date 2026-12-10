import Models.Discv5ShellCloseX86_64Linux

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux

structure Grants where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def readableRegion (s : Cpu) (a : Val) : Prop :=
  (socketRegion s).Contains a ∨ (returnSlot s).Contains a

structure Entry (g : Grants) (owned : Option Socket) (table : DescriptorTable) (s : Cpu) : Prop where
  loaded : ∀ i < image.length, s.mem.read (s.rip + BitVec.ofNat 64 i) = image[i]!.toBitVec
  live : s.ms = none
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextAligned : s.regs.rdi.toNat % 8 = 0
  codeValid : (text s.rip).Valid
  contextValid : (context s).Valid
  slotValid : (socketRegion s).Valid
  returnSlotValid : (returnSlot s).Valid
  contextApart : (text s.rip).Disjoint (context s)
  returnApart : (returnSlot s).Disjoint (context s)
  codeGrant : ∀ a, (text s.rip).Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, readableRegion s a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, (socketRegion s).Contains a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬(text s.rip).Contains (continuation s)
  slotValue : found s = slot owned
  owns : Owns table owned

/-- Change the value of one byte in the abstract memory. Keeping all other
entries in position lets this commute exactly with writes at other addresses. -/
def patchMemory (m : Mem) (a : Val) (byte : BitVec 8) : Mem :=
  ⟨(m.bytes.map fun (p, v) => (p, if p = a then byte else v)) ++ [(a, byte)]⟩

def patch (s : Cpu) (a : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := patchMemory s.mem a byte}

def Granted (g : Grants) (s : Cpu) (owned : Option Socket) (table : DescriptorTable)
    (e : Observation) : Prop :=
  (∀ i < e.width, let a := e.pc + BitVec.ofNat 64 i
    (text s.rip).Contains a ∧ g.executable a ∧ canonical a = true) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    readableRegion s b ∧ g.readable b ∧ canonical b = true) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    (socketRegion s).Contains b ∧ g.writable b ∧ canonical b = true) ∧
  (∀ call, e.call = some call → call.number = 3#64 ∧ ∃ socket,
    owned = some socket ∧ call.descriptor = socket.fd ∧ table socket.fd = some socket.identity)

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  ∀ r : GPR, r ∉ [.rax, .rcx, .rdi, .r11, .rsp] → t.regs.get r = s.regs.get r

def Peer (g : Grants) (s : Cpu) (a : Val) : Prop :=
  ¬(text s.rip).Contains a ∧ ¬(context s).Contains a ∧
  ¬(returnSlot s).Contains a ∧ g.writable a ∧ canonical a = true

def PublicEq (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
    continuation s = continuation t ∧ found s = found t

def nativeTable (table : DescriptorTable) (events : List Observation) : DescriptorTable :=
  (events.filterMap Observation.call).foldl (fun current call fd =>
    if call.number = 3#64 ∧ fd = call.descriptor then none else current fd) table

def Delivered (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (events : List Observation) : Prop :=
  match owned with
  | none => events.filterMap Observation.call = [] ∧
    pendingOperation .idle = none ∧ pendingContextAccesses .idle = []
  | some socket =>
    events.filterMap Observation.call = [⟨3, socket.fd⟩] ∧
    NativeClose .idle table (.issued socket) table ∧
    NativeClose (.issued socket) table (.detached socket) (nativeTable table events) ∧
    NativeClose (.detached socket) (nativeTable table events) (.completed socket c) (nativeTable table events) ∧
    pendingOperation (.completed socket c) = none ∧
    (∀ stage : Progress, pendingContextAccesses stage = [])

def PeerDescriptorOrder (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (before : List Observation) (fd : Address) (value : Option Nat) : Prop :=
  match owned with
  | none => nativeTable (replace table fd value) before = replace (nativeTable table before) fd value
  | some socket =>
    if (before.filterMap Observation.call).isEmpty then
      (PeerMayReplace (.issued socket) fd value →
        Owns (replace table fd value) (some socket) ∧
        release (replace table fd value) socket = replace (release table socket) fd value)
    else
      (PeerMayReplace (.detached socket) fd value →
        NativeClose (.detached socket) (replace (nativeTable table before) fd value)
          (.completed socket c) (replace (nativeTable table before) fd value) ∧
        (fd = socket.fd → replace (nativeTable table before) fd value socket.fd = value))

def Effects (owned : Option Socket) (table : DescriptorTable)
    (s t : Cpu) (events : List Observation) : Prop :=
  events.filterMap Observation.call = owned.toList.map (fun socket => ⟨3, socket.fd⟩) ∧
  nativeTable table events = (reference table (next owned)).table ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def requirements : Requirements where
  image := image
  reference := ∀ g owned table c s t events, Entry g owned table s → Finished c s t events →
    let spec := reference table (next owned)
    t.regs.rax = spec.status ∧ t.mem.readSize .q s.regs.rdi = spec.slot ∧
      nativeTable table events = spec.table
  abi := ∀ g owned table c s t events, Entry g owned table s → Finished c s t events → Preserved s t
  memorySafety := ∀ g owned table c s t events, Entry g owned table s → Finished c s t events →
    (∀ e ∈ events, Granted g s owned table e) ∧
      (∀ a, ¬(socketRegion s).Contains a → t.mem.read a = s.mem.read a)
  termination := ∀ g owned table c s, Entry g owned table s → ∃ t events, Finished c s t events ∧
    events.length ≤ 9 ∧ (∀ u other, Finished c s u other → u = t ∧ other = events) ∧
    ∀ mid steps, Replay c s.rip (continuation s) s steps mid → steps.length ≤ 9
  concurrency := ∀ g owned table c s mid t before after, Entry g owned table s →
    Replay c s.rip (continuation s) s before mid → Replay c s.rip (continuation s) mid after t →
    t.rip = continuation s →
    (∀ a byte, Peer g s a →
      Replay c s.rip (continuation s) (patch s a byte) before (patch mid a byte) ∧
      Replay c s.rip (continuation s) (patch mid a byte) after (patch t a byte)) ∧
    (∀ fd value, PeerDescriptorOrder owned table c.reply before fd value)
  publicTrace := ∀ g h owned other table otherTable c d s u t v events trace,
    Entry g owned table s → Entry h other otherTable u → PublicEq s u →
    Finished c s t events → Finished d u v trace → events = trace
  disclosure := ∀ g h owned other table otherTable c d s u t v events trace,
    Entry g owned table s → Entry h other otherTable u → PublicEq s u →
    Finished c s t events → Finished d u v trace → t.regs.rax = v.regs.rax
  timing := ∀ (cost : Observation → Nat) g h owned other table otherTable c d s u t v events trace,
    Entry g owned table s → Entry h other otherTable u → PublicEq s u →
    Finished c s t events → Finished d u v trace → (events.map cost).sum = (trace.map cost).sum
  effects := ∀ g owned table c s t events, Entry g owned table s → Finished c s t events →
    Effects owned table s t events ∧ Delivered owned table c.reply events

end Discv5.ShellClose.X86_64.Linux
