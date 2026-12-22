import ImportedProofs.Secp256k1Sign.WhoEncoderFrameRISCV64
import ImportedProofs.Secp256k1Sign.WhoSentRISCV64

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

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}


open Discv5.PacketEncode.RISCV64 (Entry Execution Outcome LinkedImage Restored checkTrace)
open Discv5.LogDistance.RISCV64 (link)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
variable {linked : LinkedImage} {code : Addr → Prop}

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes

structure EncoderRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (linked : LinkedImage) (code : Addr → Prop) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (m : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  arch : i.layout.isa = .riscv64
  top : i.layout.childSP = frameSP r.initial
  visible : ∀ q, shared r.initial i q → a.seen q
  image : ∀ q, (r.initial.mem.perm q).x = true → a.seen q → code q
  entry : Entry linked p (target r.link r.initial.pc .encode) (encoder i j) i.layout.frame
    (packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) m

structure AtSend (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n : RegisterMachine) : Prop where
  back : Running r m s
  position : s.pc = r.initial.pc + 458
  test : r.localRun 142 m s .encoded n
  live : Running r n (encodedTest.step s)
  active : Sending r.initial i j (encodedTest.step s)
  pc : (encodedTest.step s).pc = r.initial.pc + 460
  kept : Intact r.initial i (encodedTest.step s)
  sealed : ∃ out, PacketEncode.reference (packet i j pt keys sig) = .ok out ∧
    Sealed i keys out (encodedTest.step s).mem

theorem Running.test_encoded (h : Running r m s) (ip : s.pc = r.initial.pc + 458) :
    ∃ n, r.localRun 142 m s .encoded n ∧ Running r n (encodedTest.step s) := by
  have access : ∀ a ∈ Segment.encoded.operands s, a.permitted s.mem = true := by
    intro a ha
    exact False.elim (List.not_mem_nil ha)
  have step := h.block 142 .encoded ip access
  simpa only [Segment.ops,applyArgs,List.foldl_cons,List.foldl_nil] using step

theorem encoder_view {q : Addr} (v : VirtualState (translation p a.seen a.owned) m s)
    (hit : a.seen q) : (ramView p m).read8 q = s.mem.read8 q := v.ram q hit

theorem AtEncoder.advance {peer tick tr}
    (h : AtEncoder r i j pt keys sig s m n)
    (input : i.Valid) (wait : waiting i = some j)
    (rights : EncoderRights r p a linked code i j pt keys sig n)
    (run : Execution linked p (target r.link r.initial.pc .encode) (encoder i j) i.layout.frame
      (packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) peer tick n tr z)
    (restore : Restored n z)
    (result : Outcome p (encoder i j) i.layout.frame (packet i j pt keys sig)
      (SendMessage.encoderLoan i.layout code) n z) :
    ∃ w, AtSend r i j pt keys sig (projection layout z (encoderEntry r.link r.initial s)) z w := by
  let u := encoderEntry r.link r.initial s
  let t := projection layout z u
  have live : Running r n u := h.issued.running
  have start : VirtualState (translation p a.seen a.owned) n u := by
    rw [rights.map]
    exact live.mapped
  have proj := encoder_projection live.mapped rights.entry run input wait restore.1 result
  have stop : VirtualState (translation p a.seen a.owned) z t := by
    rw [rights.map]
    exact proj.mapped
  have call := h.start.call
  have pos : t.pc = r.initial.pc + 458 := by
    have pc := restore.1
    have ra : n.regs.get? .x1 = some (u.reg 1) := reg_eq (start.regs.gprs 1)
    rw [link,ra,Option.getD_some] at pc
    exact (Option.some.inj (stop.regs.pc.symm.trans pc)).trans call.back
  have valid := h.kept.valid
  have data : PreparedPacket i j pt keys sig (ramView p n) := by
    have room := valid.room
    have same : SendMessage.Changes (held i) u.mem (ramView p n) i.layout.plaintext.Contains :=
      fun q seen _ => encoder_view start (rights.visible q (.inl seen))
    have state := h.start.data.state.scratch (off := 5472) (len := 1304) valid
      (by decide) (by omega) (by decide) same
    exact ⟨state.1,rights.entry.input,h.start.data.valid⟩
  obtain ⟨active,ip,queue,out,eq,sealed⟩ := call.leave valid input wait data start.regs stop.regs restore result
  obtain ⟨_,_,effect⟩ := result
  have kept : ∀ q, a.seen q → SendMessage.encoderLoan i.layout code q →
      t.mem.read8 q = u.mem.read8 q :=
    fun q hit loan => (encoder_view stop hit).symm.trans
      ((effect.shared q (.inl loan)).trans (encoder_view start hit))
  have back : Running r z t := by
    rw [rights.ram] at proj
    apply live.resume proj
    intro q exec
    rw [← live.permission] at exec
    by_cases hit : a.seen q
    · exact kept q hit (.inl (rights.image q exec hit))
    · apply project_unchanged live.mapped proj.ram
      rw [← rights.map]
      exact fun bad => False.elim (hit bad)
  obtain ⟨w,path,next⟩ := back.test_encoded pos
  have mem : (encodedTest.step t).mem = t.mem := by rw [encoded_check _ _ pos]
  refine ⟨w,back,pos,path,next,active,ip,⟨valid,?_,?_⟩,out,eq,?_⟩
  · apply h.kept.queue.trans
    refine ⟨valid.actions.1,?_⟩
    intro q hit
    have seen := rights.visible q (.inr (.inl hit))
    rw [mem]
    exact (encoder_view stop seen).symm.trans ((queue.byte q hit).trans (encoder_view start seen))
  · intro q saved
    rw [mem]
    apply Eq.trans _ (h.kept.saved q saved)
    apply kept q (rights.visible q (.inr (.inr saved)))
    obtain ⟨b,hb,rfl⟩ := saved
    rw [← rights.top]
    have owns : i.layout.own = 112 := by rw [SendMessage.Layout.own,rights.arch]
    have size : i.layout.linkBytes = 0 := by rw [SendMessage.Layout.linkBytes,rights.arch]; rfl
    exact child_saved valid b (by omega) (by omega)
  · rw [mem]
    exact sealed.keep valid (fun q hit => (encoder_view stop (rights.visible q (.inl hit))).symm)

end Discv5.OnWhoareyou.RISCV64
