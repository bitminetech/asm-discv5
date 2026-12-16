import Proofs.Discv5SendMessageRISCV64Flag

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem load_upper {p : Placement} {u : Machine} {base stop : Address} (ready : Ready p u base stop)
    (i j : SiteIndex) (pc : u.regs.get? .PC = some (sitePC base i)) (x : Address)
    (eff : ∀ m, (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m .x17 x))
    (obs : observed u (sitePC base i) (siteAt i) = mark base i)
    (edge : BitVec.ofNat 64 (siteAt i).offset + BitVec.ofNat 64 (siteAt i).encoding.width =
      BitVec.ofNat 64 (siteAt j).offset) :
    BodyReplay base stop u [mark base i] (advanceData u (sitePC base j) .x17 x) := by
  have next : (put (put u .nextPC (fallPC base i)) .x17 x).regs.get? .nextPC = some (fallPC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := retire_at ready i pc (eff (put u .nextPC (fallPC base i))) next
  rw [obs,fallPC,pc_add _ i j _ edge] at step
  exact step

def keyTrace (base : Address) :=
  [mark base 57,mark base 58,mark base 59,mark base 60,mark base 61,mark base 62]

def sendKey (s : Machine) (base state work : Address) :=
  let a := advanceData s (sitePC base 58) .x10 state
  let b := advanceData a (sitePC base 59) .x17 12288
  let c := advanceData b (sitePC base 60) .x17 13064
  let d := advanceData c (sitePC base 61) .x11 (work+13064)
  let e := advanceData d (sitePC base 62) .x12 16
  called e (childPC base .random) (sitePC base 63)

theorem send_key {p : Placement} {s : Machine} {base stop state work : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (root : s.regs.get? .x21 = some state)
    (scratch : s.regs.get? .x26 = some work)
    (aligned : Sail.BitVec.access (childPC base .random) 0 = 0#1) :
    BodyReplay base stop s (keyTrace base) (sendKey s base state work) ∧
    Kept s (sendKey s base state work) := by
  let a := advanceData s (sitePC base 58) .x10 state
  let b := advanceData a (sitePC base 59) .x17 12288
  let c := advanceData b (sitePC base 60) .x17 13064
  let d := advanceData c (sitePC base 61) .x11 (work+13064)
  let e := advanceData d (sitePC base 62) .x12 16
  have ka : Kept s a := advance_kept (.refl s) _ _ _ rfl
  have kb : Kept s b := advance_kept ka _ _ _ rfl
  have kc : Kept s c := advance_kept kb _ _ _ rfl
  have kd : Kept s d := advance_kept kc _ _ _ rfl
  have ke : Kept s e := advance_kept kd _ _ _ rfl
  have r57 : BodyReplay base stop s [mark base 57] a := by
    have run := move_register (region _ (.refl s) rfl) 57 pc (.Regidx 21) (.Regidx 10) state rfl root
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have r58 := load_upper (region _ ka rfl) 58 59 (read_put _ _ _) 12288 (fun _ => rfl) rfl rfl
  have r59 : BodyReplay base stop b [mark base 59] c := by
    have reg : b.regs.get? .x17 = some 12288 := advance_value _ _ _ _ (by decide)
    have run := add_register_immediate (region _ kb rfl) 59 (read_put _ _ _)
      (.Regidx 17) (.Regidx 17) 776 12288 rfl reg
    rw [registerStep,fallPC,pc_add _ 59 60 _ rfl] at run
    exact run
  have r60 : BodyReplay base stop c [mark base 60] d := by
    have slot : c.regs.get? .x17 = some 13064 := advance_value _ _ _ _ (by decide)
    have addr : c.regs.get? .x26 = some work := by
      unfold c b a
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact scratch
    have run := add_registers (region _ kc rfl) 60 (read_put _ _ _)
      (.Regidx 17) (.Regidx 26) (.Regidx 11) work 13064 rfl addr slot
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have r61 : BodyReplay base stop d [mark base 61] e := by
    have run := add_register_immediate (region _ kd rfl) 61 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 16 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 61 62 _ rfl] at run
    exact run
  have r62 : BodyReplay base stop e [mark base 62] (sendKey s base state work) :=
    call (region _ ke rfl) 62 63 (read_put _ _ _) .random (-7870) rfl rfl rfl aligned
      (region _ (kept_put ke .nextPC _ rfl) rfl).compressed
  exact ⟨r57.append (r58.append (r59.append (r60.append (r61.append r62)))),
    kept_put (kept_put (kept_put ke .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def encodeTrace (base : Address) := [mark base 88,mark base 89,mark base 90,mark base 91,mark base 92]

def sendEncode (s : Machine) (base head peer secret message : Address) :=
  let t89 := advanceData s (sitePC base 89) .x10 head
  let t90 := advanceData t89 (sitePC base 90) .x11 peer
  let t91 := advanceData t90 (sitePC base 91) .x12 secret
  let t92 := advanceData t91 (sitePC base 92) .x13 message
  called t92 (childPC base .encode) (sitePC base 93)

theorem send_encode {p : Placement} {s : Machine} {base stop head peer secret message : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 88))
    (a88 : s.regs.get? .x20 = some head)
    (a89 : s.regs.get? .x9 = some peer)
    (a90 : s.regs.get? .x23 = some secret)
    (a91 : s.regs.get? .x24 = some message)
    (aligned : Sail.BitVec.access (childPC base .encode) 0 = 0#1) :
    BodyReplay base stop s (encodeTrace base) (sendEncode s base head peer secret message) ∧
    Kept s (sendEncode s base head peer secret message) := by
  let t89 := advanceData s (sitePC base 89) .x10 head
  let t90 := advanceData t89 (sitePC base 90) .x11 peer
  let t91 := advanceData t90 (sitePC base 91) .x12 secret
  let t92 := advanceData t91 (sitePC base 92) .x13 message
  have k89 : Kept s t89 := advance_kept (.refl s) _ _ _ rfl
  have k90 : Kept s t90 := advance_kept k89 _ _ _ rfl
  have k91 : Kept s t91 := advance_kept k90 _ _ _ rfl
  have k92 : Kept s t92 := advance_kept k91 _ _ _ rfl
  have r88 : BodyReplay base stop s [mark base 88] t89 := by
    have h88 : s.regs.get? .x20 = some head := by
      exact a88
    have run := move_register (region _ (.refl s) rfl) 88 pc
      (.Regidx 20) (.Regidx 10) head rfl (h88)
    rw [registerStep,fallPC,pc_add _ 88 89 _ rfl] at run
    exact run
  have r89 : BodyReplay base stop t89 [mark base 89] t90 := by
    have h89 : t89.regs.get? .x9 = some peer := by
      unfold t89
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a89
    have run := move_register (region _ k89 rfl) 89 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) peer rfl (h89)
    rw [registerStep,fallPC,pc_add _ 89 90 _ rfl] at run
    exact run
  have r90 : BodyReplay base stop t90 [mark base 90] t91 := by
    have h90 : t90.regs.get? .x23 = some secret := by
      unfold t90 t89
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a90
    have run := move_register (region _ k90 rfl) 90 (read_put _ _ _)
      (.Regidx 23) (.Regidx 12) secret rfl (h90)
    rw [registerStep,fallPC,pc_add _ 90 91 _ rfl] at run
    exact run
  have r91 : BodyReplay base stop t91 [mark base 91] t92 := by
    have h91 : t91.regs.get? .x24 = some message := by
      unfold t91 t90 t89
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact a91
    have run := move_register (region _ k91 rfl) 91 (read_put _ _ _)
      (.Regidx 24) (.Regidx 13) message rfl (h91)
    rw [registerStep,fallPC,pc_add _ 91 92 _ rfl] at run
    exact run
  have r92 : BodyReplay base stop t92 [mark base 92] (sendEncode s base head peer secret message) :=
    call (region _ k92 rfl) 92 93 (read_put _ _ _) .encode (-5356) rfl rfl rfl aligned
      (region _ (kept_put k92 .nextPC _ rfl) rfl).compressed
  exact ⟨r88.append (r89.append (r90.append (r91.append (r92)))),kept_put (kept_put (kept_put k92 .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.SendMessage.RISCV64
