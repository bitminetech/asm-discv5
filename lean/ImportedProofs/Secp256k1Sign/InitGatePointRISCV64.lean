import ImportedProofs.Secp256k1Sign.InitBeginRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

def through (xs : History) (e : Edge) (s t : CPU) : History :=
  (xs ++ [(.args e,s)]) ++ [(.call e,t)]

def copyHistory (q : Boot g label a) (u v : CPU) : History :=
  through (keyHistory q u v) .secret (evalArgs keyTest v) (atSecret v)

def pointHistory (q : Boot g label a) (u v t : CPU) : History :=
  through (copyHistory q u v) .decompress t (atExpand t)

variable {tr : StartTrace}

theorem Begun.secret (h : Begun q u v tr) (env : Hardware q)
    (ok : a.scalar = some d) (site : SecretSite f (atSecret v) d) :
    ∃ r : CopyLoan p .secret (atSecret v),
      Gate q (keyHistory q u v ++ [(.args .secret,evalArgs keyTest v)])
        (keyCallees tr) (atSecret v) .secret r.m := by
  have k := h.started.result
  have pos := (key_valid k.pos k.result ok).1
  have args := h.reached.step env.toPlatform (.args .secret) pos rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform site.sitePC
  obtain ⟨r,rfl⟩ := env.copy jump (.inl rfl)
  exact ⟨r,jump⟩

theorem Gate.secret {r : CopyLoan p .secret s} {tr}
    (h : Gate q xs ys s .secret r.m) (env : Hardware q)
    (src : SecretSite f s d) (move : CopyRun r 32 t tr) (site : ExpandSite f (atExpand t) a d) :
    ExpandAccess (invoke p.link f .decompress (atExpand t)) ∧
    ∃ n, Gate q ((xs ++ [(.call .secret,s)]) ++ [(.args .decompress,t)])
      (ys ++ [.copy tr]) (atExpand t) .decompress n := by
  have pos := move.resume h.sitePC
  have text := src.outside move q.text.first.key.stage
  rw [atExpand,(decompress_args t).1.memory] at text
  have reached : Reached q (xs ++ [(.call .secret,s)]) (ys ++ [.copy tr]) t := by
    have same := move.permissions
    obtain ⟨n,run,proj,rfl⟩ := move
    exact h.release (.copy r (.inl ⟨rfl,rfl⟩) (r.entry h.sitePC) run proj) proj.mapped same text
  have args := reached.step env.toPlatform (.args .decompress) pos rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform site.sitePC
  exact ⟨(env.expand jump).1,_,jump⟩

theorem Gate.expanded {ts} (h : Gate q xs ys (atExpand t) .decompress m)
    (env : Hardware q) (point : PointRun p v t u a d ts) :
    Reached q (xs ++ [(.call .decompress,atExpand t)]) (ys ++ [.expand ts.expand]) u := by
  obtain ⟨_,apart,scope,live⟩ := env.expand h
  obtain ⟨input,run⟩ := point.point
  let ticks := List.ofFn (fun i : Fin ts.expand.length => env.peer (.call .decompress) i.val)
  obtain ⟨n,out,native,mapped⟩ := run.native (ticks := ticks) ⟨point.site.key,input.entry⟩ live (by simp [ticks])
  refine h.release (.expand run native) mapped (point.permissions apart) ?_
  intro i hi
  have keep := Crypto.ARM64.Imported.read8_of_cell _ (run.frame _ (apart i hi).1 (apart i hi).2)
  rw [invoke_memory] at keep
  exact keep

end Discv5.Init.RISCV64
