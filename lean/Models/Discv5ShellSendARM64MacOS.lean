import Models.Discv5ShellSendARM64MacOSImage
import Requirements.Discv5ShellSockaddrARM64MacOS
import Reference.Discv5ShellSend

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline

abbrev Site := Fin 41

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)
def childBase (base : Address) : Address := base - 816#64
def childReturn (base : Address) : Address := sitePC base 21
def continuation (s : State) : Address := s.readReg64 .lr
def code (s : State) : Region := ⟨s.pc, 164⟩
def childCode (s : State) : Region := ⟨childBase s.pc, 164⟩
def frame (s : State) : Region := ⟨s.sp - 192#64, 192⟩
def context (s : State) : Region := ⟨s.readReg64 .x0, 64⟩
def actionStorage (s : State) : Action → Region
  | .other _ => ⟨s.readReg64 .x1, 16⟩
  | .send _ bytes => ⟨s.readReg64 .x1, 56 + bytes.length⟩
def eventStorage (s : State) : Region := ⟨s.readReg64 .x2, 24⟩
def sockaddrAddress (s : State) : Address := (frame s).base + 64#64

def readBytes (m : Memory) (first : Address) (length : Nat) : List UInt8 :=
  (List.range length).map fun i => UInt8.ofBitVec (m.read8 (first + BitVec.ofNat 64 i))

def encodeSocket (s : State) (socket : Socket) : Prop :=
  s.mem.read64 (context s).base = socket.descriptor.toBitVec ∧
  s.mem.read64 ((context s).base + 8#64) = socket.family.toBitVec

def encodeAction (s : State) : Action → Prop
  | .other kind => s.mem.read64 (s.readReg64 .x1 + 8#64) = kind.toBitVec
  | .send endpoint bytes =>
    s.mem.read64 (s.readReg64 .x1 + 8#64) = 1#64 ∧
    Discv5.ShellSockaddr.ARM64.Encoded (s.writeReg64 .x0 (s.readReg64 .x1 + 16#64)) endpoint ∧
    s.mem.read64 (s.readReg64 .x1 + 48#64) = BitVec.ofNat 64 bytes.length ∧
    readBytes s.mem (s.readReg64 .x1 + 56#64) bytes.length = bytes

def encodeEvent (initial finished : State) (event : SentEvent) : Prop :=
  finished.mem.read64 (eventStorage initial).base = event.size.toBitVec ∧
  finished.mem.read64 ((eventStorage initial).base + 8#64) = event.kind.toBitVec ∧
  finished.mem.read64 ((eventStorage initial).base + 16#64) = event.error.toBitVec

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

def readable (s : State) (action : Action) (a : Address) : Prop :=
  (frame s).Contains a ∨ (context s).Contains a ∨ (actionStorage s action).Contains a

def writable (s : State) (a : Address) : Prop :=
  (frame s).Contains a ∨ (eventStorage s).Contains a

inductive Binding where
  | unresolved | resolved
  deriving DecidableEq

def Binding.address (helper api : Address) : Binding → Address
  | .unresolved => helper
  | .resolved => api

structure Loader where
  api : Import → Address
  binding : Import → Binding
  binder : Address
  threadErrno : Address

def helperStack (s : State) : Region := ⟨s.sp - 208#64, 16⟩
def errnoStorage (loader : Loader) : Region := ⟨loader.threadErrno, 4⟩

def loaderCode (base : Address) : List Region :=
  [⟨stubPC base .sendto, 12⟩, ⟨stubPC base .errno, 12⟩, ⟨helperPC base .sendto, 8⟩,
   ⟨helperPC base .errno, 8⟩, ⟨commonPC base, 24⟩]

def loaderData (base : Address) : List Region :=
  [⟨lazySlot base .sendto, 8⟩, ⟨lazySlot base .errno, 8⟩,
   ⟨helperPC base .sendto + 8, 4⟩, ⟨helperPC base .errno + 8, 4⟩, ⟨binderSlot base, 8⟩]

def executableRegions (s : State) : List Region := code s :: childCode s :: loaderCode s.pc

def importTarget (loader : Loader) (base : Address) (name : Import) : Address :=
  Binding.address (helperPC base name) (loader.api name) (loader.binding name)

structure Entry (loader : Loader) (table : DescriptorTable) (socket : Socket) (action : Action) (s : State) : Prop where
  image : ImageLoaded s.pc s.mem
  childImage : Discv5.ShellSockaddr.ARM64.ImageLoaded .macos (childBase s.pc) s.mem
  stub : ∀ name, Discv5.ShellNow.ARM64.System.Loaded (stubWords name) (stubPC s.pc name) s.mem
  helper : ∀ name, Discv5.ShellNow.ARM64.System.Loaded ((helperWords name).take 2) (helperPC s.pc name) s.mem
  common : Discv5.ShellNow.ARM64.System.Loaded commonWords (commonPC s.pc) s.mem
  running : s.status = .Running
  stackRoom : 208 ≤ s.sp.toNat
  codeRoom : 816 ≤ s.pc.toNat
  stackAligned : s.sp.toNat % 16 = 0
  contextAligned : (context s).base.toNat % 8 = 0
  actionAligned : (actionStorage s action).base.toNat % 8 = 0
  eventAligned : (eventStorage s).base.toNat % 8 = 0
  errnoAligned : loader.threadErrno.toNat % 4 = 0
  valid : ∀ r ∈ executableRegions s ++ loaderData s.pc ++
    [frame s, helperStack s, context s, actionStorage s action, eventStorage s, errnoStorage loader], r.Valid
  disjointWrites : ∀ w ∈ [frame s, helperStack s, eventStorage s, errnoStorage loader],
    ∀ r ∈ executableRegions s ++ loaderData s.pc ++ [context s, actionStorage s action], r.Disjoint w
  separateWritable : [frame s, helperStack s, eventStorage s, errnoStorage loader].Pairwise Region.Disjoint
  disjointLoader : (executableRegions s ++ loaderData s.pc).Pairwise Region.Disjoint
  read : ∀ r ∈ [frame s, context s, actionStorage s action, errnoStorage loader],
    s.mem.canRead r.base r.size = true
  write : ∀ r ∈ [frame s, eventStorage s, errnoStorage loader], s.mem.canWrite r.base r.size = true
  helperRead : ∀ name, loader.binding name = .unresolved →
    s.mem.canRead (helperStack s).base (helperStack s).size = true
  helperWrite : ∀ name, loader.binding name = .unresolved →
    s.mem.canWrite (helperStack s).base (helperStack s).size = true
  slotsApart : ∀ r ∈ executableRegions s ++ [context s, actionStorage s action],
    ∀ name, r.Disjoint ⟨lazySlot s.pc name, 8⟩
  slotRead : ∀ name, s.mem.canRead (lazySlot s.pc name) 8 = true
  slotWrite : ∀ name, loader.binding name = .unresolved → s.mem.canWrite (lazySlot s.pc name) 8 = true
  slotBound : ∀ name, s.mem.read64 (lazySlot s.pc name) = importTarget loader s.pc name
  indexRead : ∀ name, s.mem.canRead (helperPC s.pc name + 8) 4 = true
  indexBound : ∀ name, s.mem.read32 (helperPC s.pc name + 8) = bindIndex name
  binderRead : s.mem.canRead (binderSlot s.pc) 8 = true
  binderBound : s.mem.read64 (binderSlot s.pc) = loader.binder
  executableReturns : ∀ a ∈ [continuation s, loader.api .sendto, loader.api .errno, loader.binder],
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true ∧ ∀ r ∈ executableRegions s, ¬r.Contains a
  distinctReturns : [continuation s, loader.api .sendto, loader.api .errno, loader.binder].Nodup
  owns : Owns table socket
  descriptorFits : socket.descriptor.toNat < 2^31
  wellFormed : action.WellFormed
  socketEncoding : encodeSocket s socket
  actionEncoding : encodeAction s action

def mutable (loader : Loader) (s : State) (p : Address) : Prop :=
  writable s p ∨ ((∃ name, loader.binding name = .unresolved) ∧ (helperStack s).Contains p) ∨
    (errnoStorage loader).Contains p ∨
    (loader.binding .sendto = .unresolved ∧ (Region.mk (lazySlot s.pc .sendto) 8).Contains p) ∨
    (loader.binding .errno = .unresolved ∧ (Region.mk (lazySlot s.pc .errno) 8).Contains p)

theorem Entry.validData {loader table socket act s} (e : Entry loader table socket act s)
    (r : Region) (mem : r ∈ [frame s, context s, actionStorage s act, eventStorage s]) : r.Valid := by
  apply e.valid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp

theorem Entry.codeValid {loader table socket act s} (e : Entry loader table socket act s) : (code s).Valid :=
  e.valid _ (by simp [executableRegions])

theorem Entry.childCodeValid {loader table socket act s} (e : Entry loader table socket act s) : (childCode s).Valid :=
  e.valid _ (by simp [executableRegions])

theorem Entry.returnOutside {loader table socket act s} (e : Entry loader table socket act s) :
    ¬ (code s).Contains (continuation s) ∧ ¬ (childCode s).Contains (continuation s) := by
  have h := (e.executableReturns (continuation s) (by simp)).2.2
  exact ⟨h _ (by simp [executableRegions]), h _ (by simp [executableRegions])⟩

theorem Entry.liveOutside {loader table socket act s} (e : Entry loader table socket act s)
    {r : Region} (region : r ∈ executableRegions s ++ [context s, actionStorage s act])
    {p : Address} (inside : r.Contains p) : ¬mutable loader s p := by
  have disjoint (w : Region) (mem : w ∈ [frame s, helperStack s, eventStorage s, errnoStorage loader]) :=
    e.disjointWrites w mem r (by
      simp only [List.mem_append] at region ⊢
      rcases region with h | h
      · exact .inl (.inl h)
      · exact .inr h) p inside
  rintro ((stack | event) | ⟨_, helper⟩ | thread | ⟨_, send⟩ | ⟨_, err⟩)
  · exact disjoint _ (by simp) stack
  · exact disjoint _ (by simp) event
  · exact disjoint _ (by simp) helper
  · exact disjoint _ (by simp) thread
  · exact e.slotsApart r region .sendto p inside send
  · exact e.slotsApart r region .errno p inside err

structure SendCall where
  descriptor : BitVec 32
  payloadAddress : Address
  payloadLength : Address
  flags : BitVec 32
  destinationAddress : Address
  destinationLength : BitVec 32
  deriving DecidableEq

def arguments (s : State) : SendCall :=
  ⟨(s.readReg64 .x0).truncate 32, s.readReg64 .x1, s.readReg64 .x2,
    (s.readReg64 (.gpr 3)).truncate 32, s.readReg64 (.gpr 4), (s.readReg64 (.gpr 5)).truncate 32⟩

def SendCall.Permitted (call : SendCall) (m : Memory) : Prop :=
  call.flags = 0 ∧ m.canRead call.payloadAddress call.payloadLength.toNat = true ∧
    m.canRead call.destinationAddress call.destinationLength.toNat = true

structure SendEffect where
  call : SendCall
  payload : List UInt8
  destination : List UInt8
  completion : Completion
  deriving DecidableEq

def transferred (c : Completion) (s : State) : SendEffect :=
  let call := arguments s
  ⟨call, readBytes s.mem call.payloadAddress call.payloadLength.toNat,
    readBytes s.mem call.destinationAddress call.destinationLength.toNat, c⟩

def reply (c : Completion) : Address :=
  match c with
  | .accepted count => BitVec.ofNat 64 count
  | .rejected _ => 0xffffffffffffffff#64

structure Volatile where
  gpr : BitVec 5 → BitVec 64
  simd : BitVec 5 → BitVec 128
  flags : PState
  fpsr : BitVec 32

def Volatile.return (abi : Volatile) (value : Address) (s : State) : State :=
  {s with
    pc := s.readReg64 .lr
    regs := ⟨fun i => if i = 0 then value
      else if i.toNat < 18 ∨ i = 30 then abi.gpr i else s.regs.read i⟩
    vregs := ⟨fun i => if 8 ≤ i.toNat ∧ i.toNat < 16 then
      (abi.simd i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64 else abi.simd i⟩
    pstate := abi.flags, fpsr := abi.fpsr}

structure Environment where
  completion : Completion
  sendClobber : Volatile
  errnoClobber : Volatile
  binderClobber : Volatile

def Environment.Ready (env : Environment) (socket : Socket) (action : Action) : Prop :=
  ∀ request, route .macos socket action = .issue request → env.completion.Valid .macos request

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def sendReturn (loader : Loader) (env : Environment) (s : State) : State :=
  let result := env.sendClobber.return (reply env.completion) s
  match env.completion with
  | .accepted _ => result
  | .rejected error => result.setMem (result.mem.write32 loader.threadErrno error.toBitVec)

def lazyResume (base : Address) : Import → Address
  | .sendto => sitePC base 30
  | .errno => sitePC base 32

def boundReturn (base : Address) (loader : Loader) (env : Environment) (name : Import) (s : State) : State :=
  {s with
    pc := loader.api name, sp := s.sp + 16,
    mem := s.mem.write64 (lazySlot base name) (loader.api name),
    regs := ⟨fun i => if 8 < i.toNat ∧ i.toNat < 18 then env.binderClobber.gpr i else s.regs.read i⟩,
    vregs := ⟨fun i => if i.toNat < 8 then s.vregs.read i
      else if i.toNat < 16 then (env.binderClobber.simd i).extractLsb' 64 64 ++ (s.vregs.read i).truncate 64
      else env.binderClobber.simd i⟩,
    pstate := env.binderClobber.flags, fpsr := env.binderClobber.fpsr}

def BindArguments (base : Address) (name : Import) (s : State) : Prop :=
  s.readReg64 .lr = lazyResume base name ∧ s.mem.canRead s.sp 16 = true ∧
  s.mem.read64 s.sp = (bindIndex name).zeroExtend 64 ∧
  s.mem.read64 (s.sp + 8) = loaderCookie base ∧ s.mem.canWrite (lazySlot base name) 8 = true

inductive Observation where
  | ordinary (access : Discv5.ShellSockaddr.ARM64.Observation)
  | child (access : Discv5.ShellSockaddr.ARM64.Observation)
  | bind (pc : Address) (operation : Import) (index : BitVec 32) (stack slot : Address)
  | send (pc : Address) (call : SendCall)
  | errno (pc address : Address)
  deriving DecidableEq

def observe (ins : Instr) (s : State) : Discv5.ShellSockaddr.ARM64.Observation :=
  match ins with
  | .ldrLit .W32 _ _ off => ⟨s.pc, some (s.pc + off, 4), none⟩
  | _ => Discv5.ShellSockaddr.ARM64.observe ins s

inductive ErrorState where
  | idle | success | pending | reported
  deriving DecidableEq

def errorAfter (c : Completion) : ErrorState :=
  match c with
  | .accepted _ => .success
  | .rejected _ => .pending

inductive Replay (env : Environment) (loader : Loader) (base stop : Address) :
    ErrorState → State → List Observation → List SendEffect → ErrorState → State → Prop where
  | done (phase s) : Replay env loader base stop phase s [] [] phase s
  | step {phase final s t trace sent ins} (i : Site) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base i.val →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay env loader base stop phase ((program base).evalInst ins s) trace sent final t →
      Replay env loader base stop phase s (.ordinary (observe ins s) :: trace) sent final t
  | loaderStep {phase final s t trace sent ins} (region : Region) :
      s.status = .Running → s.pc ≠ stop → region ∈ loaderCode base → region.Contains s.pc →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay env loader base stop phase ((program base).evalInst ins s) trace sent final t →
      Replay env loader base stop phase s (.ordinary (observe ins s) :: trace) sent final t
  | child {phase final s u t events trace sent} :
      s.pc = childBase base → s.pc ≠ stop →
      Discv5.ShellSockaddr.ARM64.Completed .macos (childBase base) (childReturn base) s events u →
      Replay env loader base stop phase u trace sent final t →
      Replay env loader base stop phase s (events.map Observation.child ++ trace) sent final t
  | bind {phase final s t trace sent} (name : Import) :
      s.status = .Running → s.pc ≠ stop → s.pc = loader.binder →
      BindArguments base name s →
      Replay env loader base stop phase (boundReturn base loader env name s) trace sent final t →
      Replay env loader base stop phase s
        (.bind s.pc name (bindIndex name) s.sp (lazySlot base name) :: trace) sent final t
  | send {s t trace sent final} :
      s.status = .Running → s.pc ≠ stop → s.pc = loader.api .sendto → s.readReg64 .lr = lazyResume base .sendto →
      (arguments s).Permitted s.mem →
      (errorAfter env.completion = .pending → s.mem.canWrite loader.threadErrno 4 = true) →
      Replay env loader base stop (errorAfter env.completion) (sendReturn loader env s) trace sent final t →
      Replay env loader base stop .idle s
        (.send s.pc (arguments s) :: trace) (transferred env.completion s :: sent) final t
  | errno {s t trace sent final} :
      s.status = .Running → s.pc ≠ stop → s.pc = loader.api .errno → s.readReg64 .lr = lazyResume base .errno →
      Replay env loader base stop .reported (env.errnoClobber.return loader.threadErrno s) trace sent final t →
      Replay env loader base stop .pending s (.errno s.pc loader.threadErrno :: trace) sent final t

end Discv5.ShellSend.ARM64.MacOS
