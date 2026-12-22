import ImportedProofs.Secp256k1Sign.WhoSampleKeepRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Random.RISCV64
open Discv5.SendMessage (Generator Within)
open Discv5.SendMessage.RISCV64 (Scheduled)
open Discv5.Reseed.RISCV64 (NativeABI)
open Discv5.PacketEncode.RISCV64 (translation ramView)
open Discv5.Bucket.RISCV64 (Placement)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 30000
set_option maxHeartbeats 1700000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout}
  {p q : Placement} {m n : RegisterMachine}

open Discv5.Reseed.RISCV64 (saveLocations)

variable {a b : DrawSpace} {link : Hash.RISCV64.LinkedImage}

variable {site : Sample} {off : BitVec 64}


open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {tr : List Access}


variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {x y : RegisterMachine}

structure SampleStart (r : Runtime layout ordinary) (p : Placement) (a : DrawSpace)
    (link : Hash.RISCV64.LinkedImage) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (u : CPU) (m : RegisterMachine) : Prop where
  live : Running r m u
  call : SampleCall r.link r.initial i j site off u
  kept : Intact r.initial i u
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  space : RandomSpace r a
  maps : DrawMapping layout p a
  grant : DrawGrant p a link i u m
  generator : Generator (ramView p m) i.layout i.send (site.before i)

structure Taken (r : Runtime layout ordinary) (p : Placement) (a : DrawSpace)
    (link : Hash.RISCV64.LinkedImage) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (u : CPU) (m n : RegisterMachine) (tr : List Access) : Prop where
  start : SampleStart r p a link i j site off u m
  run : SampleRun site p a link i u m n tr
  live : Running r n (projection layout n u)
  kept : Intact r.initial i (projection layout n u)
  active : Sending r.initial i j (projection layout n u)
  pc : (projection layout n u).pc = r.initial.pc + off

theorem SampleStart.take (h : SampleStart r p a link i j site off u m)
    (run : SampleRun site p a link i u m n tr) : Taken r p a link i j site off u m n tr := by
  obtain ⟨live,kept,active,pc⟩ := h.call.finish h.live h.kept h.free h.space h.maps h.grant run
  exact ⟨h,run,live,kept,active,pc⟩

theorem SampleStart.pair (one : SampleStart r p a link i j site off u m)
    (two : SampleStart d q b link k j site off v n) (same : Common r d) (pub : SearchPublic i k) :
    ∃ x y tr, Taken r p a link i j site off u m x tr ∧ Taken d q b link k j site off v n y tr ∧
      ticks link u = ticks link v := by
  have rhs := two.call
  rw [← same.link] at rhs
  obtain ⟨x,y,tr,left,right,bound⟩ := one.call.pair rhs pub same.pc (by rw [frameSP,frameSP,same.stack])
    one.kept.valid two.kept.valid one.generator two.generator one.grant two.grant
  exact ⟨x,y,tr,one.take left,two.take right,bound⟩

end Discv5.OnWhoareyou.RISCV64
