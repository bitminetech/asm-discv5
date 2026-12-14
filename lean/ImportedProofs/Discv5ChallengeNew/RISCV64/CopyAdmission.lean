import ImportedProofs.Discv5ChallengeNew.RISCV64.CopyDeployment

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Copy.RISCV64 (input output pointer sourcePointer count)
open Discv5.Reseed.RISCV64 (CopyPeerAuthority)
variable {field : Field}

theorem copy_regions (state : VirtualState layout m current) (args : CopyArgs linked s current field) :
    Discv5.Copy.RISCV64.input m = field.source linked s ∧ output m = field.target s := by
  obtain ⟨dst, src, width, _⟩ := Discv5.Random.RISCV64.native_copy_registers state
  have size : (count m).toNat = field.width := width.trans args.size
  rw [Discv5.Copy.RISCV64.input, output, src, dst, args.src, args.dst, size]
  constructor
  · exact congrArg (Region.mk (field.source linked s).base) (field.member linked s).2.symm
  · rfl

theorem Field.read (field : Field) (linked : LinkedImage) (s : CPU) {a : Addr}
    (hit : (field.source linked s).Contains a) : InLoans (readLoans linked s) a :=
  ⟨_, List.mem_append_left _ (List.mem_append_left _ (field.member linked s).1), hit⟩

theorem copy_admission (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (before : CallerState layout ordinary linked s initial m current)
    (args : CopyArgs linked s current field) :
    CopyGrant layout copy (fieldBase linked) m ∧
    (∀ peer : PeerWrite layout ordinary, CopyPeerAuthority copy (fieldBase linked) m peer) := by
  have reg2 := before.native.regs.gprs 2
  have reg10 := before.native.regs.gprs 10
  have reg11 := before.native.regs.gprs 11
  have reg12 := before.native.regs.gprs 12
  have reg1 := before.native.regs.gprs 1
  change (m.regs.get? .x2).map id = some (current.reg 2#5) at reg2
  change (m.regs.get? .x10).map id = some (current.reg 10#5) at reg10
  change (m.regs.get? .x11).map id = some (current.reg 11#5) at reg11
  change (m.regs.get? .x12).map id = some (current.reg 12#5) at reg12
  change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg1
  simp only [Option.map_id, id_eq] at reg2 reg10 reg11 reg12 reg1
  obtain ⟨source, target⟩ := copy_regions before.native args
  have ret := (Discv5.Random.RISCV64.native_copy_registers before.native).2.2.2.trans args.link
  obtain ⟨fit, align, even, below⟩ := copy_layout linked field
  obtain ⟨valid, inside⟩ := field.region entry.slotFits
  have owned (a : Addr) (h : (output m).Contains a) : InLoans (writeLoans s) a :=
    ⟨slot s, by simp [writeLoans], inside a (target ▸ h)⟩
  have read (a : Addr) (h : (Discv5.Copy.RISCV64.input m).Contains a) : InLoans (readLoans linked s) a :=
    field.read linked s (source ▸ h)
  have seen (a : Addr) (h : (Discv5.Copy.RISCV64.input m).Contains a) : protectedAddress linked s a := by
    obtain ⟨r, member, cell⟩ := read a h
    exact ⟨r, List.mem_append_left _ member, cell⟩
  have callee : Discv5.Copy.RISCV64.Entry copy (fieldBase linked) m := by
    refine ⟨copy_loaded entry platform image before, before.native.regs.pc.trans (congrArg some args.pc),
      ?_, ?_, ?_, ?_, fit, ?_, ?_, target.symm ▸ valid, ?_, align,
      ⟨_, reg2.trans (congrArg some args.sp), (stack_geometry entry.stackDepth entry.stackAligned).2.2.1⟩,
      ?_, ?_, ?_, ?_⟩
    · simp only [pointer, reg10, Option.getD_some]
    · simp only [sourcePointer, reg11, Option.getD_some]
    · simp only [count, reg12, Option.getD_some]
    · simp only [Discv5.Copy.RISCV64.link, reg1, Option.getD_some]
    · rw [source]
      exact entry.inputFits _ (field.member linked s).1
    · intro a src dst
      exact entry.separated a (owned a dst) (read a src)
    · intro a code cell
      exact entry.separated a (owned a cell) ⟨_, by simp [readLoans, fieldBase, codeLoans], code⟩
    · rw [ret]
      exact even
    · rw [ret]
      exact platform.executable field
    · rw [ret]
      exact fun hit => Nat.not_lt_of_ge below hit.2
    · rw [source, target]
      exact platform.ram _ before.system before.physical field
  have grant := copy_grant_from_caller entry platform.mapping callee seen owned
  exact ⟨grant, copy_peer_from_caller entry grant (fun _ h => platform.backing ▸ h) seen⟩

end Discv5.ChallengeNew.RISCV64
