import ImportedProofs.Secp256k1Sign.WhoWindowRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (NativeEffects)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.DeriveKeys.RISCV64 (World Invocation Live)
open Crypto.ARM64.Imported (caller_region_contains_offset)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {child : TranslatedMemory} {v : CPU} {l : LinkLayout}

open AES128GHASH.RV64 (octets)

theorem Across.material (h : Across s i t u) (a : Loan i j) (old : Material i j u.mem) :
    Material i j t.mem := by
  have same (q : Addr) (seen : i.layout.scratch.Contains q) := h.mem q (.inl (.inr seen))
  refine ⟨old.scalar.transfer ?_,?_,?_,old.localId.transfer ?_,old.remoteId.transfer ?_⟩
  · intro k hk
    have size : k < 32 := by simpa only [Vector.length_toList] using hk
    exact same _ (a.scalar.2 _ (caller_region_contains_offset _ a.scalar.1 k size))
  · intro k hk
    exact (h.mem _ (.inl (.inl (a.peer.2 _ (caller_region_contains_offset _ a.peer.1 k hk))))).trans
      (old.peer k hk)
  · intro k hk
    exact (same _ (a.salt.2 _ (caller_region_contains_offset _ a.salt.1 k hk))).trans
      (old.challenge k hk)
  · intro k hk
    have size : k < 32 := by simpa only [Vector.length_toList] using hk
    exact same _ (a.first.2 _ (caller_region_contains_offset _ a.first.1 k size))
  · intro k hk
    have size : k < 32 := by simpa only [Vector.length_toList] using hk
    have hit := a.second.2 _ (caller_region_contains_offset _ a.second.1 k size)
    rw [remote_offset i j] at hit
    exact same _ hit

theorem Across.prepared (h : Across s i t u) (valid : i.layout.Valid i.send)
    (wait : waiting i = some j) (old : Prepared i j pt u.mem) : Prepared i j pt t.mem := by
  refine ⟨h.material (loan valid wait) old.inputs,old.state.keep valid
    (fun q hit => h.mem q (.inl hit)),?_⟩
  intro n change
  exact old.signing n (fun q hit off => (change q hit off).trans (h.mem q (.inl hit)))

theorem Across.derived (h : Across s i t u) (a : Loan i j) (old : Derived i j u.mem (u.reg 10)) :
    Derived i j t.mem (t.reg 10) := by
  refine ⟨(h.reg _).trans old.status,?_⟩
  intro keys ok
  rw [← old.encoded keys ok]
  unfold octets
  apply List.map_congr_left
  intro b hb
  have hit := a.keys.2 _ (caller_region_contains_offset _ a.keys.1 b (List.mem_range.mp hb))
  erw [h.mem _ (.inl (.inr hit))]
  rfl


structure AfterDerive (s : CPU) (i : Input) (j : Nat) (pt : Vector UInt8 33) (u : CPU) : Prop where
  key : publicKey (ephemeral i) = some pt
  wait : waiting i = some j
  kept : Intact s i u
  active : Active s i j u
  pc : u.pc = s.pc + if (DeriveKeys.reference (derivation i j)).isSome then 186 else 510
  used : Consumed i u.mem
  result : Derived i j u.mem (u.reg 10)
  data : SignData i j pt u.mem

variable {program : DeriveKeys.RISCV64.LinkLayout} {c : Invocation program}

structure KdfAccess (r : Runtime layout ordinary) (i : Input) (m : RegisterMachine)
    (c : Invocation program) : Prop where
  machine : c.world.entered = m
  view : Window r i c.world.memory c.world.ordinary
  stack : SendMessage.Within (DeriveKeys.RISCV64.stack c.cpu) i.layout.stack

structure KdfStart (r : Runtime layout ordinary) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (c : Invocation program) (s : CPU) : Prop where
  call : DeriveCall r.link r.initial i j c.cpu
  data : Prepared i j pt c.cpu.mem
  wait : waiting i = some j
  key : publicKey (ephemeral i) = some pt
  live : Running r c.world.entered s
  access : KdfAccess r i c.world.entered c
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  intact : Intact r.initial i c.cpu

theorem AtDerive.start {w v' y ev'} (h : AtDerive r p a i j pt s m n z w v' y ev ev')
    (access : KdfAccess r i y c)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)) :
    KdfStart r i j pt c (deriveEntry r.link r.initial (both r p a s z v')) := by
  have live : Running r c.world.entered (deriveEntry r.link r.initial (both r p a s z v')) := by
    rw [access.machine]
    exact h.issued.running
  have bridge := (access.view.cross live.mapped c.world.entry).flip
  exact ⟨bridge.derive h.call,bridge.prepared h.kept.valid h.accepted.wait h.bytes,h.accepted.wait,
    h.accepted.key,live,⟨rfl,access.view,access.stack⟩,free,bridge.intact h.kept⟩

end Discv5.OnWhoareyou.RISCV64
