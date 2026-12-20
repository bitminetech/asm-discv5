import ImportedProofs.Secp256k1Sign.RecordSeedRISCV64
import Equal.Discv5CopyRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory ScheduledCopyPath CopyPeerAuthority PeerWrite applyHistory scheduledCopy)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Baseline (Address)
open private Discv5.Copy.RISCV64.actual from Equal.Discv5CopyRISCV64

set_option maxRecDepth 28000
set_option maxHeartbeats 1900000

variable {layout : TranslatedMemory} {p : Placement} {base : Address} {s t : RegisterMachine} {m : Arm64.Memory}

theorem copy_read (map : ∀ q, p.physical q = layout.backing q) (view : layout.Agrees s m)
    (addr : Address) (n : Nat) (seen : ∀ i < n, layout.observed (addr + BitVec.ofNat 64 i)) :
    inputBytes p s n addr = Copy.ARM64.readBytes m addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    rw [inputBytes,Copy.ARM64.readBytes]
    have front := seen 0 (by omega)
    rw [BitVec.add_zero] at front
    congr 1
    · change (s.mem[(p.physical addr).toNat]?).getD 0 = _
      rw [map]
      exact view _ front
    · apply ih
      intro j fit
      have h := seen (1+j) (by omega)
      rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
      exact h

structure Transfer (layout : TranslatedMemory) (p : Placement) (base : Address) (s t : RegisterMachine)
    (m : Arm64.Memory) (bs : Bytes) (events : List Access) (policy : Policy layout p) (tick : Nat) : Prop where
  admitted : Entry p base s
  call : Call base s t events
  steps : events.length = 7 * bs.length + 2
  path : ScheduledCopyPath layout p.ordinary base s (during policy tick events.length) events
    (applyHistory (during policy tick events.length).reverse t)
  writes : layout.Agrees t (m.writeBytes (pointer s) bs)
  next : t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 bs.length)
  pc : t.regs.get? .PC = some (link s)
  kept : Kept s t
  frame : RAMFrame p.ordinary s t

theorem transfer {bs : Bytes} (grant : Entry p base s) (len : (output s).size = bs.length)
    (src : Buffer m (sourcePointer s) bs)
    (map : ∀ q, p.physical q = layout.backing q) (view : layout.Agrees s m)
    (seen : ∀ i < bs.length, layout.observed (sourcePointer s + BitVec.ofNat 64 i))
    (dest : Exclusive layout (pointer s) bs.length)
    (permits : ∀ peer : PeerWrite layout p.ordinary, CopyPeerAuthority p base s peer)
    (policy : Policy layout p) (tick : Nat) :
    ∃ t events, Transfer layout p base s t m bs events policy tick := by
  obtain ⟨t,events,call,bound⟩ := (_root_.RISCV64.discv5_copy.equal.termination p base s grant).1
  obtain ⟨_,kept,write,cursor,frame⟩ := Discv5.Copy.RISCV64.actual grant call
  have abi := _root_.RISCV64.discv5_copy.equal.abi p base s t events grant call
  have bytes : disclosed p s = bs := by
    change inputBytes p s (output s).size (sourcePointer s) = _
    rw [len,copy_read map view _ _ seen]
    exact src
  rw [bytes] at write
  rw [len] at bound
  refine ⟨t,events,grant,call,bound,scheduledCopy grant call permits _ (during_length policy tick _),
    ?_,?_,abi.2.2,kept,frame⟩
  · intro q h
    rw [write]
    exact copy_projection _ view map dest q h
  · rw [cursor,← len,output]
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Transfer.public {a b : Bytes} {n : Arm64.Memory} {u v : RegisterMachine}
    {xs ys : List Access} {policy policy' : Policy layout p} {tick tick' : Nat}
    (first : Transfer layout p base s u m a xs policy tick)
    (second : Transfer layout p base t v n b ys policy' tick') (eq : SamePublic s t) :
    xs = ys := (_root_.RISCV64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _
      first.admitted second.admitted eq first.call second.call).1

end Discv5.RecordBuild.RISCV64
