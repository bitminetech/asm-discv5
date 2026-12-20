import ImportedProofs.Secp256k1Sign.NestedRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length hashSHASteps scopedHashSchedule)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5300000
set_option maxRecDepth 34000

def signChild (linked : LinkLayout) (prior : CPU) :=
  entryStateAt linked (linkedAddress linked) (prepared prior)

theorem sign_entry_eq (linked : LinkLayout) (prior : CPU) :
    Edge.sign.entryState linked (linkedAddress linked) (Edge.sign.prepare prior) =
      signChild linked prior := by cases linked <;> rfl

theorem sign_memory (linked : LinkLayout) (prior : CPU) : (signChild linked prior).mem = prior.mem := by
  rw [← sign_entry_eq, Edge.entryState]
  change (Edge.sign.prepare prior).mem = _
  exact (Edge.sign.arguments_effect prior).2.2

def signArgumentsTick (linked : LinkLayout) (before : CPU) (tick : Nat) : Nat :=
  hashBodyTick linked tick + hashSHASteps (hashImage linked) (hashEntry linked (Edge.digest.prepare before))

def signBodyTick (linked : LinkLayout) (before : CPU) (tick : Nat) : Nat :=
  signArgumentsTick linked before tick + (Edge.sign.arguments linked).length + 1

structure SignLoader (layout : TranslatedMemory) (linked : LinkLayout) (s : CPU) (scope : BorrowScope) : Prop where
  entry : Buffers s
  caller : CallerCode layout linked s
  away : ∀ j < (image linked).length, ¬ (stack s).Contains (linkedAddress linked + BitVec.ofNat 64 j)
  images : SignImages s (signAddress linked)
  code : SignText (signAddress linked) s
  visible : ∀ p, residentByte (signAddress linked) p → layout.observed p
  key : ∀ p, (callerKey s).Contains p → layout.observed p
  held : Held scope s (signAddress linked)
  protectedBytes : ∀ p, layout.observed p → scope.protected p

structure Prefix (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat)
    (entered m previous final : RegisterMachine) (s domain challenge ephemeral before prior : CPU) : Prop where
  past : CopyPrefix layout ordinary entered s linked (fun copy => copy.peersAt linked env tick)
    (peerWindow env tick (entryPrefix linked).length) .destination m ephemeral
  fourth : CopyStage layout ordinary entered s linked .destination
    (CopyEdge.destination.peersAt linked env tick) m previous ephemeral before
  copies : CopiedPreimage s domain challenge ephemeral before layout.observed
  hash : let child := hashEntry linked (Edge.digest.prepare before)
    HashStage layout ordinary linked entered previous final s before prior
      (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
      (env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length))
      (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick))

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}

namespace Prefix
variable (h : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior)
include h

theorem eager : KeepsEager s.mem (signChild linked prior).mem := by
  rw [sign_memory]
  exact (h.past.eager.trans h.fourth.eager).trans h.hash.eager

theorem resident (loader : SignLoader layout linked s scope) :
    ImageMemory (signAddress linked) s (signChild linked prior) := by
  constructor
  · intro p hp
    rw [sign_memory]
    exact h.hash.outside h.copies loader.entry.stackSize p (loader.visible p hp)
      (fun near => loader.images.separate p near hp)
  · intro p _
    refine ⟨?_, h.eager p⟩
    rw [sign_memory]; exact (h.hash.state.permissions p).symm

theorem launch (loader : SignLoader layout linked s scope) :
    ∃ c : Nested (signAddress linked), c.cpu = signChild linked prior ∧
      Site linked s c.cpu ∧ Launch linked (linkedAddress linked) prior (inputs s) c ∧
      Loan c scope ∧ Linux.Live (signAddress linked) c.cpu := by
  obtain ⟨input,sp,key,out⟩ := h.hash.prepared h.copies loader.entry.stackSize loader.entry.keyRead.valid
    loader.key loader.entry.keySeparate
  have pos := site loader.entry h.hash.pc sp key out h.hash.state.permissions
  have mem := h.resident loader
  obtain ⟨c,eq,loan⟩ := pos.nested loader.images loader.held mem h.eager
  refine ⟨c,eq,?_,⟨h.hash.pc,input,eq⟩,loan,?_⟩
  · rw [eq]; exact pos
  · rw [eq]; exact loader.code.live loader.images pos.permissions mem

end Prefix

structure Dispatch (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (final child : RegisterMachine)
    (before prior : CPU) : Prop where
  run : let start := signArgumentsTick linked before tick
    let args := Edge.sign.arguments linked
    let pending := env (start + args.length)
    ∃ ready, ScheduledLocal layout ordinary linked (linkedAddress linked) final
        (peerWindow env start args.length) args (wrapperObservations prior args) ready ∧
      PeerLocalPath layout ordinary ready [pending] [(Edge.sign.site linked).instr] child ∧
      NativeEffects (applyPeer ready pending) child
  view : VirtualState layout child (signChild linked prior)
  system : SystemRegistersAgree final child
  metadata : RAMFrame ordinary final child
  seen : ∀ a ∈ Edge.sign.fetches linked (linkedAddress linked), a.Within layout.observed

theorem Prefix.dispatch (h : Prefix layout ordinary linked env tick entered m previous final s
    domain challenge ephemeral before prior) (loader : SignLoader layout linked s scope)
    (platform : PeerPlatform layout ordinary entered s) :
    ∃ child, Dispatch layout ordinary linked env tick final child before prior := by
  have code := loader.caller.retained_sites h.hash.state.permissions fun j hi =>
    h.hash.outside h.copies loader.entry.stackSize _ (loader.caller.observed j hi) (loader.away j hi)
  let atTick := signArgumentsTick linked before tick
  let count := (Edge.sign.arguments linked).length
  obtain ⟨ready,child,args,call,view,system,ram,effects,seen⟩ :=
    Edge.sign.enter_child linked (linkedAddress linked) platform h.hash.state.view h.hash.state.system
      h.hash.state.permissions h.hash.state.frame h.hash.pc
      (fun i hi => code i (edge_sites .sign linked i hi)) (by cases linked <;> decide +kernel)
      (peerWindow env atTick count) (peerWindow_length ..) (env (atTick + count))
  rw [sign_entry_eq] at view
  exact ⟨child,⟨ready,args,call,effects⟩,view,system,ram,seen⟩

end Discv5.IDSign.RISCV64
