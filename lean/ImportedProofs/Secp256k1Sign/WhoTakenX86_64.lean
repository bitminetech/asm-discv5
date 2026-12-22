import ImportedProofs.Secp256k1Sign.WhoSampleKeepX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Discv5.Random.X86_64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}


open Crypto.HMACSHA256.X86_64 (savedBase)

variable {sha : Val} {d : UInt32} {auth owner : Crypto.Baseline.Authority} {tr : List Event}

structure SampleStart (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (sha : Val) (d : UInt32) (auth : Crypto.Baseline.Authority) (u : Cpu) : Prop where
  call : SampleCall l s i j site off u
  kept : Intact s i u
  sub : Within (Reseed.X86_64.privateStack u) i.layout.stack
  grant : Entry (target l s.rip site.edge) sha d u auth
  generator : Generator (byteView u.mem) i.layout i.send (site.before i)

structure Taken (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (site : Sample)
    (off : BitVec 64) (sha : Val) (d : UInt32) (auth : Crypto.Baseline.Authority) (u v : Cpu) (tr : List Event) : Prop where
  start : SampleStart l s i j site off sha d auth u
  run : SampleRun site l s i sha d auth u v tr
  kept : Intact s i v
  active : Sending s i j v
  pc : v.rip = s.rip + off

theorem SampleStart.take (h : SampleStart l s i j site off sha d auth u)
    (run : SampleRun site l s i sha d auth u v tr) :
    Taken l s i j site off sha d auth u v tr := by
  obtain ⟨active,ip⟩ := h.call.after run.2.2.2
  exact ⟨h,run,h.kept.sample h.call h.sub h.grant run,active,ip⟩

theorem SampleStart.pair (a : SampleStart l s i j site off sha d auth u)
    (b : SampleStart l t k j site off sha d owner v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y tr, Taken l s i j site off sha d auth u x tr ∧ Taken l t k j site off sha d owner v y tr := by
  obtain ⟨x,y,tr,left,right⟩ := a.call.pair b.call pub pc sp a.kept.valid b.kept.valid
    a.generator b.generator a.sub b.sub a.grant b.grant
  exact ⟨x,y,tr,a.take left,b.take right⟩

end Discv5.OnWhoareyou.X86_64
