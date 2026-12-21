import ImportedProofs.Secp256k1Sign.InitLocatedX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : Cpu}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

theorem Positions.append {j : Journey} {xs ys : List Block}
    (left : Positions p s a j xs) (right : Positions p s a j ys) :
    Positions p s a j (xs ++ ys) := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    rw [Positions] at left
    exact ⟨left.1,ih left.2⟩

theorem Refused.positions {xs} (h : Refused p s a u v xs) (env : FrontAccess p label s a) :
    Positions p s a (openingAt s u v) (path (route a)) := by
  obtain ⟨bad,start,result⟩ := h
  rw [route_rejected bad,path]
  have close := (start.rejected env.isolation bad).1
  have status : code a = 2 := close.effect.status.symm
  have endAt : Closing f (rejectState v) (code a) := by
    rw [status,← start.launch.matchFrame]
    exact close.ready
  have pos := start.result.pos
  have fail : v.regs.rax = 4 := by rw [start.key_status,keyStatus,bad];rfl
  obtain ⟨pc,live,regs,_⟩ := key_check v f.base pos.live pos.pc (by rw [fail];decide) p.rejectPC
  rw [fail,if_neg (by decide)] at pc
  have sp : (execute keyTest v).regs.get .rsp = f.sp := by rw [regs]; exact pos.stack
  exact start.located.append ⟨⟨pc,live,sp⟩,⟨endAt,result⟩,trivial⟩

theorem Transaction.middle (h : Transaction g label s a d z last tr)
    (access : FrontAccess p label s a) :
    Positions p s a (bodyAt a z) body := by
  have front := h.run.front
  have pt := front.point
  have hashed := front.entropy.hash
  have seed := front.entropy.seed
  have env := access.entropy _ _ _ front.first _ _ _ _ pt
  have input := pt.ready_limits hashed env.stage env.separate
  have config := pt.seed_config hashed env.stage env.separate
  have space := (env.seed _ _ hashed).1
  have cfg : Slice (byteView z.front.seed.mem) f.config 152 a.byte :=
    fun i hi => (seed.kept space.config space.frame i hi).trans (config i hi)
  obtain ⟨r,run⟩ := seed.call
  have afterSeed := (run.resume seed.site.sitePC seed.site.dst).1
  have key := front.first.result
  have tested := (key_valid key.pos key.result front.scalar p.rejectPC).1
  obtain ⟨_,move⟩ := pt.move
  obtain ⟨_,_,expand⟩ := pt.point
  have afterPoint := (expand.resume pt.site.sitePC pt.site.dst).1
  have table := h.run.table
  obtain ⟨_,id⟩ := table.identity
  obtain ⟨_,pub⟩ := table.key
  obtain ⟨_,endpoint⟩ := table.endpoint
  have sign := h.run.sign.signed
  exact ⟨tested,pt.initial.sitePC,move.resume pt.initial.sitePC,pt.site.sitePC,afterPoint,
    pt.ready.sitePC,⟨hashed.post.pos,input⟩,seed.site.sitePC,
    ⟨afterSeed,cfg⟩,table.start.sitePC,id.resume,table.compressed.sitePC,
    pub.resume,table.node.sitePC,endpoint.resume,table.record.sitePC,⟨sign.pos,sign.built.status⟩,trivial⟩

end Discv5.Init.X86_64
